#!/usr/bin/env python3
"""Read-only exact-pinned source inventory. No object acceptance or build."""
import argparse
import hashlib
import json
import pathlib
import re
import subprocess

PIN = "09b97db5764ade1246bfb77206baa1b124760958"
TARGET = "MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerShort"
TARGET_BLOB = "06074739a37ce55dc364be10144f5437c53a1573"

def header_imports(source):
    # Nested Lean block comments, copyright headers and line comments.
    # Stop at first non-header token, not at first comment.
    lines, buf, depth, i = [], [], 0, 0
    while i < len(source):
        pair = source[i:i+2]
        if pair == "/-":
            if depth == 0:
                buf.append(" ")
            depth += 1
            i += 2
            continue
        if depth and pair == "-/":
            depth -= 1
            i += 2
            continue
        if not depth and pair == "--":
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
            continue
        c = source[i]
        i += 1
        if c == "\n":
            lines.append("".join(buf))
            buf = []
        elif not depth:
            buf.append(c)
        if not depth and lines:
            line = lines.pop().strip()
            if line and line not in ("prelude", "module"):
                match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+([\w'.«»]+(?:\s+[\w'.«»]+)*)", line)
                if not match:
                    if line.split()[0] in ("import", "public", "private", "meta"):
                        raise ValueError("unsupported import/header syntax: " + line)
                    break
                yield from match.group(1).split()
    else:
        if depth:
            raise ValueError("unterminated block comment")
        if "".join(buf).strip():
            line = "".join(buf).strip()
            if line.startswith("import "):
                yield from line.split()[1:]

def selftest():
    cases = [
        ("/- copyright -/\nimport A\n", ["A"]),
        ("/- a /- nested -/ b -/\nimport A -- comment\nimport B C\n/-! doc -/\ndef x := 0\n", ["A","B","C"]),
        ("module\npublic import A\nmeta import B\nnamespace Foo\n", ["A","B"]),
        ("import A\n/- comment -/\nimport B\n", ["A","B"]),
        ("import A", ["A"]),
    ]
    for source, expected in cases:
        actual = list(header_imports(source))
        assert actual == expected, (actual, expected)

def main():
    selftest()
    p = argparse.ArgumentParser()
    p.add_argument("--repo", type=pathlib.Path, required=True)
    p.add_argument("--out", type=pathlib.Path, required=True)
    p.add_argument("--max-modules", type=int, default=400)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=False)
    def git(*args):
        return subprocess.check_output(["git","-C",str(a.repo),*args])
    def blob(m):
        return git("rev-parse",PIN+":"+m.replace(".","/")+".lean").decode().strip()
    assert blob(TARGET)==TARGET_BLOB
    visited, active, order = {}, set(), []
    def visit(m):
        if m in visited:
            return
        if m in active or len(visited)+len(active)>=a.max_modules:
            raise RuntimeError("cycle or bounded closure exceeded: "+m)
        active.add(m)
        path=m.replace(".","/")+".lean"
        raw=git("show",PIN+":"+path)
        imports=list(header_imports(raw.decode("utf-8")))
        if m.endswith("Chen1973Lemma6Equation19UniformMoments"):
            assert "MathlibNt.AnalyticNumberTheory.Chen1973.Chen1973Lemma6Equation19MomentTransport" in imports
        for d in imports:
            if d.startswith("MathlibNt."):
                visit(d)
        dst=a.out/"src"/path
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.write_bytes(raw)
        visited[m]={"module":m,"git_blob":blob(m),"sha256":hashlib.sha256(raw).hexdigest(),"imports":imports}
        order.append(m)
        active.remove(m)
    visit(TARGET)
    manifest={"upstream_pin":PIN,"target":TARGET,"source_inventory_only":True,"modules":[visited[m] for m in order],"outside_namespace_imports":sorted({d for v in visited.values() for d in v["imports"] if not d.startswith("MathlibNt.")})}
    (a.out/"closure.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print("SOURCE_INVENTORY",len(order))
    print("No compiler acceptance: compare source imports against Lean module headers before use.")

if __name__=="__main__":
    main()
