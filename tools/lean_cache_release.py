#!/usr/bin/env python3
"""Transfer lean-cache-v1 bundles using the authenticated GitHub CLI.

Only manifest.json, SHA256SUMS, and the manifest's numbered object chunks are
transferred. No credentials are read by this program. Successful transfer is
byte verification, not evidence of Lean importability or kernel acceptance.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
from urllib.parse import quote


class TransferError(RuntimeError):
    pass


CHUNK = re.compile(r"objects\.tar\.gz\.part[0-9]{5,}")
SHA256 = re.compile(r"[0-9a-f]{64}")
MAX_METADATA = 128 * 1024 * 1024


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def no_symlinks(path: Path) -> Path:
    """Reject an existing symlink anywhere in a supplied filesystem path."""
    path = Path(os.path.abspath(path))
    for part in (path, *path.parents):
        if part.is_symlink():
            raise TransferError(f"symbolic link is not allowed: {part}")
    return path


def asset_name(name: object) -> str:
    if not isinstance(name, str) or not (
        name in {"manifest.json", "SHA256SUMS"} or CHUNK.fullmatch(name)
    ):
        raise TransferError(f"unexpected bundle asset name: {name!r}")
    return name


def relative_path(path: object) -> None:
    if (not isinstance(path, str) or not path or "\\" in path or ":" in path
            or "\x00" in path or any(ord(c) < 32 for c in path)):
        raise TransferError("unsafe entry path in manifest")
    p = PurePosixPath(path)
    if p.is_absolute() or any(x in {".", ".."} for x in path.split("/")):
        raise TransferError(f"unsafe entry path in manifest: {path!r}")
    if p.as_posix() != path:
        raise TransferError(f"noncanonical entry path in manifest: {path!r}")


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise TransferError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def metadata(path: Path) -> bytes:
    no_symlinks(path)
    if not path.is_file() or path.stat().st_size > MAX_METADATA:
        raise TransferError(f"missing or oversized metadata: {path.name}")
    return path.read_bytes()


def read_bundle(directory: Path, *, verify_chunks: bool = True) -> dict:
    directory = no_symlinks(directory)
    try:
        manifest = json.loads(metadata(directory / "manifest.json"),
                              object_pairs_hook=unique_keys)
        lines = metadata(directory / "SHA256SUMS").decode("ascii").splitlines()
    except (ValueError, UnicodeError) as exc:
        raise TransferError("invalid bundle metadata") from exc
    if not isinstance(manifest, dict) or manifest.get("schema") != "lean-cache-v1":
        raise TransferError("unsupported manifest schema")
    chunks = manifest.get("chunks")
    if not isinstance(chunks, list) or not chunks:
        raise TransferError("manifest must contain object chunks")
    expected = {"manifest.json": digest(directory / "manifest.json")}
    sizes = {"manifest.json": (directory / "manifest.json").stat().st_size}
    for index, chunk in enumerate(chunks):
        if not isinstance(chunk, dict):
            raise TransferError("invalid chunk descriptor")
        name = asset_name(chunk.get("path"))
        size, checksum = chunk.get("size"), chunk.get("sha256")
        if not CHUNK.fullmatch(name) or name in expected:
            raise TransferError("duplicate or invalid object chunk")
        if name != f"objects.tar.gz.part{index:05d}":
            raise TransferError("object chunks must be in contiguous numbered order")
        if type(size) is not int or size <= 0:
            raise TransferError(f"invalid chunk size: {name}")
        if not isinstance(checksum, str) or not SHA256.fullmatch(checksum):
            raise TransferError(f"invalid chunk hash: {name}")
        expected[name], sizes[name] = checksum, size
    entries = manifest.get("entries", [])
    if not isinstance(entries, list):
        raise TransferError("invalid entries list")
    for entry in entries:
        if not isinstance(entry, dict):
            raise TransferError("invalid entry descriptor")
        relative_path(entry.get("path"))
    sums = {}
    for line in lines:
        match = re.fullmatch(r"([0-9a-f]{64}) [ *](.+)", line)
        if not match:
            raise TransferError("invalid SHA256SUMS line")
        checksum, name = match.groups()
        asset_name(name)
        if name in sums:
            raise TransferError(f"duplicate checksum: {name}")
        sums[name] = checksum
    if sums != expected:
        raise TransferError("SHA256SUMS and manifest disagree")
    expected["SHA256SUMS"] = digest(directory / "SHA256SUMS")
    sizes["SHA256SUMS"] = (directory / "SHA256SUMS").stat().st_size
    if verify_chunks:
        for name, checksum in expected.items():
            path = no_symlinks(directory / name)
            if not path.is_file() or path.stat().st_size != sizes[name] or digest(path) != checksum:
                raise TransferError(f"local asset missing or corrupt: {name}")
    return {"manifest": manifest, "hashes": expected, "sizes": sizes}


def run_gh(args: list[str], *, check: bool = True):
    try:
        result = subprocess.run(["gh", *args], stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True, timeout=3600)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise TransferError("GitHub CLI is unavailable or timed out") from exc
    if result.returncode == 4 or (result.returncode and any(
            marker in result.stderr.lower() for marker in
            ("gh auth login", "not logged into any github hosts", "authentication required"))):
        raise TransferError("GitHub CLI authentication is unavailable; use an existing authorized gh session. No sign-in was started.")
    if check and result.returncode:
        # Never echo stderr: authentication helpers and HTTP errors may contain URLs.
        raise TransferError(f"GitHub CLI failed (exit {result.returncode}); check gh authentication and network access")
    return result


def release_info(repo: str, tag: str) -> dict | None:
    endpoint = f"repos/{repo}/releases/tags/{quote(tag, safe='')}"
    result = run_gh(["api", "--hostname", "github.com", "--include", endpoint], check=False)
    statuses = re.findall(r"(?m)^HTTP/[0-9.]+\s+(\d{3})\b", result.stdout)
    status = int(statuses[-1]) if statuses else None
    if status == 404:
        return None
    if result.returncode or status != 200:
        raise TransferError(f"cannot read release (HTTP {status or 'unknown'}); no release was created")
    try:
        release = json.loads(result.stdout.replace("\r\n", "\n").split("\n\n", 1)[1])
        if type(release["id"]) is not int:
            raise ValueError("invalid release id")
        return release
    except (KeyError, IndexError, ValueError, TypeError) as exc:
        raise TransferError("invalid GitHub release response") from exc


def release_assets(repo: str, release_id: int) -> dict:
    result = run_gh(["api", "--hostname", "github.com", "--paginate",
                     f"repos/{repo}/releases/{release_id}/assets?per_page=100"])
    decoder, text, position, assets = json.JSONDecoder(), result.stdout, 0, {}
    try:
        while position < len(text):
            if text[position].isspace():
                position += 1
                continue
            page, position = decoder.raw_decode(text, position)
            if not isinstance(page, list):
                raise ValueError("assets page is not an array")
            for asset in page:
                name = asset["name"]
                if not isinstance(name, str) or name in assets:
                    raise ValueError("duplicate or invalid remote asset name")
                assets[name] = asset
    except (KeyError, ValueError, TypeError) as exc:
        raise TransferError("invalid GitHub assets response") from exc
    return assets


def download(repo: str, tag: str, name: str, path: Path) -> None:
    asset_name(name)
    no_symlinks(path)
    if path.exists():
        raise TransferError("download destination must be a new temporary file")
    run_gh(["release", "download", tag, "--repo", f"github.com/{repo}", "--pattern", name,
            "--output", str(path)])
    if not path.is_file() or path.is_symlink():
        raise TransferError(f"download did not create a regular file: {name}")


def checked_download(repo: str, tag: str, name: str, path: Path,
                     checksum: str, size: int) -> None:
    download(repo, tag, name, path)
    if path.stat().st_size != size or digest(path) != checksum:
        raise TransferError(f"downloaded asset checksum mismatch: {name}")


def check_location(repo: str, tag: str) -> None:
    if (not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo)
            or any(x in {".", ".."} for x in repo.split("/"))):
        raise TransferError("repository must be OWNER/NAME on github.com")
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/-]*", tag) or ".." in tag:
        raise TransferError("invalid release tag")


def publish(bundle: Path, repo: str, tag: str, target: str | None = None,
            draft: bool = False) -> dict:
    check_location(repo, tag)
    bundle = no_symlinks(bundle)
    if "#" in str(bundle):
        raise TransferError("bundle path cannot contain '#' because gh uses it for asset labels")
    info = read_bundle(bundle)
    release = release_info(repo, tag)
    if release is None:
        if not target or not re.fullmatch(r"[0-9a-fA-F]{40}", target):
            raise TransferError("creating a release requires --target with an exact 40-character commit SHA")
        args = ["release", "create", tag, "--repo", f"github.com/{repo}", "--target", target,
                "--title", tag, "--notes", "Lean cache objects. Transfer integrity is separate from Lean/kernel verification."]
        if draft:
            args.append("--draft")
        run_gh(args)
        release = release_info(repo, tag)
        if release is None:
            raise TransferError("release creation outcome could not be verified; do not retry blindly")
    assets = release_assets(repo, release["id"])
    hashes, sizes = info["hashes"], info["sizes"]
    skipped, uploaded = [], []
    with tempfile.TemporaryDirectory(prefix="lean-cache-release-") as directory:
        temp = Path(directory)
        # Check every existing asset before performing any upload.
        for name, checksum in hashes.items():
            if name in assets:
                checked_download(repo, tag, name, temp / name, checksum, sizes[name])
                (temp / name).unlink()
                skipped.append(name)
        # Publish metadata last so an incomplete release is not a valid bundle.
        order = [x["path"] for x in info["manifest"]["chunks"]] + ["SHA256SUMS", "manifest.json"]
        for name in order:
            if name not in assets:
                run_gh(["release", "upload", tag, str(bundle / name), "--repo", f"github.com/{repo}"])
                uploaded.append(name)
        final_assets = release_assets(repo, release["id"])
        if not set(hashes).issubset(final_assets):
            raise TransferError("release is missing uploaded assets")
        if uploaded:
            for name, checksum in hashes.items():
                path = temp / name
                if path.exists():
                    path.unlink()
                checked_download(repo, tag, name, path, checksum, sizes[name])
                path.unlink()
    return {"status": "TRANSFER_VERIFIED", "repository": repo, "tag": tag,
            "url": release.get("html_url"), "uploaded": uploaded, "skipped": skipped,
            "verified_assets": len(hashes), "manifest_sha256": hashes["manifest.json"],
            "lean_verified": False, "kernel_verified": False}


def fetch(output: Path, repo: str, tag: str, manifest_sha256: str | None = None) -> dict:
    check_location(repo, tag)
    if manifest_sha256 is not None and not SHA256.fullmatch(manifest_sha256):
        raise TransferError("invalid expected manifest SHA-256")
    output = no_symlinks(output)
    output.mkdir(parents=True, exist_ok=True)
    release = release_info(repo, tag)
    if release is None:
        raise TransferError("release does not exist")
    assets = release_assets(repo, release["id"])
    if not {"manifest.json", "SHA256SUMS"}.issubset(assets):
        raise TransferError("release metadata is incomplete")
    skipped, downloaded = [], []
    with tempfile.TemporaryDirectory(prefix=".lean-cache-transfer-", dir=output) as directory:
        temp = Path(directory)
        for name in ["manifest.json", "SHA256SUMS"]:
            size = assets[name].get("size")
            if type(size) is not int or not 0 < size <= MAX_METADATA:
                raise TransferError(f"invalid remote metadata size: {name}")
            download(repo, tag, name, temp / name)
        info = read_bundle(temp, verify_chunks=False)
        hashes, sizes = info["hashes"], info["sizes"]
        if manifest_sha256 and hashes["manifest.json"] != manifest_sha256:
            raise TransferError("release manifest does not match the pinned SHA-256")
        if not set(hashes).issubset(assets):
            raise TransferError("release is missing object chunks")
        previous = no_symlinks(output / "manifest.json")
        if previous.exists() and digest(previous) != hashes["manifest.json"]:
            raise TransferError("output contains a different manifest; choose a fresh directory")
        for name, checksum in hashes.items():
            destination = no_symlinks(output / name)
            if destination.exists() and not destination.is_file():
                raise TransferError(f"destination is not a regular file: {name}")
            if destination.exists() and destination.stat().st_size == sizes[name] and digest(destination) == checksum:
                skipped.append(name)
                continue
            if name not in {"manifest.json", "SHA256SUMS"}:
                checked_download(repo, tag, name, temp / name, checksum, sizes[name])
                os.replace(temp / name, destination)
            downloaded.append(name)
        # Metadata becomes visible only after every chunk has passed verification.
        for name in ["SHA256SUMS", "manifest.json"]:
            if name not in skipped:
                os.replace(temp / name, output / name)
    return {"status": "TRANSFER_VERIFIED", "repository": repo, "tag": tag,
            "output": str(output), "downloaded": downloaded, "skipped": skipped,
            "verified_assets": len(hashes), "manifest_sha256": hashes["manifest.json"],
            "lean_verified": False, "kernel_verified": False}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    pub = sub.add_parser("publish", help="upload objects and verify actual downloaded bytes")
    pub.add_argument("--bundle", type=Path, required=True)
    pub.add_argument("--target", help="exact commit SHA, required to create a new release")
    pub.add_argument("--draft", action="store_true")
    get = sub.add_parser("fetch", help="download or resume a complete cache bundle")
    get.add_argument("--output", type=Path, required=True)
    get.add_argument("--manifest-sha256", help="expected hash obtained through a trusted channel")
    for p in (pub, get):
        p.add_argument("--repo", required=True)
        p.add_argument("--tag", required=True)
    args = parser.parse_args(argv)
    try:
        result = (publish(args.bundle, args.repo, args.tag, args.target, args.draft)
                  if args.command == "publish" else
                  fetch(args.output, args.repo, args.tag, args.manifest_sha256))
    except (TransferError, OSError) as exc:
        print(json.dumps({"status": "ERROR", "error": str(exc)}), file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
