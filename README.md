# G19 local WSL cache

This is a separate binary-cache branch, pinned to bootstrap 46e1b27e and
proof source 389faa6e. The archived objects have an explicit SHA256 manifest
and an isolated import/replay gate. A local restore independently checks
the actual cell05 endpoint. No new row proof credit is assigned.

Fetch without checking out this binary branch, extract restore_cache.py
using git show, and run it with --repo, --runtime and --cache-ref. The
source/data bootstrap must already have completed.
