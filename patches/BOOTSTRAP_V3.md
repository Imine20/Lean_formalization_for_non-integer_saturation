# Public dependency bootstrap: Windows fetch / WSL build

Select `scripts/prepare_dependencies_v3.py`. The successful Windows fetch receipt and all nine checkouts are retained; do not fetch again. Source003 changes only the fetch-receipt repository comparison: a normalized absolute `E:/path` route equals its corresponding `/mnt/e/path`. All commit, config, Source-manifest SHA, patch and actual-command checks stay unchanged. Relative paths and dot/dot-dot traversal components are rejected. It does not assert arbitrary cross-machine filesystem identity.

For the Linux build stage, use Python3 and the official Linux Lean4.24 Lake in WSL, with its bin directory on PATH, then call the v3 script with `--stage build --fetch-receipt /mnt/e/.../verification_results/dependencies_fetch001/RESULT.json --output /mnt/e/.../verification_results/dependencies_build001`. The dependency build directories must still be fresh. Keep the actual completed fetch output and its Source002 provenance unchanged; no prior compile/proof success is inferred from fetching or this syntactic route adapter.

The two exact patched Sources, upstream Apache license, package pins and full 185-boundary coherent Source-build requirement remain as listed in PATCH_MANIFEST.json and BOOTSTRAP_V2.md.
