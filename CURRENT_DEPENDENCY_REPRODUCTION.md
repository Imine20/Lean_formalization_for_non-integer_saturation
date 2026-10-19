# Current dependency reproduction entry point

Use `scripts/prepare_dependencies_v5.py` for this release. The v1/v2/v3/v4 scripts
and `patches/BOOTSTRAP_V2.md` / `BOOTSTRAP_V3.md` are retained development history,
not alternative current instructions. This document covers dependency preparation;
a successful dependency build is not the independent 772-module acceptance result.

Use Python 3.8 or later and Git. Use the official Linux Lean 4.24.0 distribution
whose executable SHA is pinned in `dependency-lock.json`. Its `bin` directory
contains Lake, Lean, `clang`, `ld.lld`, and `leanc`; no global PATH or Git changes
are needed. Set `LEAN4_ROOT` below to that distribution's absolute Linux path.
Use the same official distribution as the canonical README: `LEAN4_ROOT="$RUNTIME"`.
On Windows, run the probe and build commands inside WSL from the selected checkout.
A Linux filesystem is generally preferable for this many small files; a checkout
backed by Windows NTFS through `/mnt/<drive>` is supported for compatibility, not
as a performance recommendation. Fetch/JS installation can also run with Windows
Python. The script normalizes only a Windows drive path and its corresponding
WSL route; native Linux checkout paths are accepted directly.

From a fresh clone of this repository, run:

```sh
python3 -B scripts/prepare_dependencies_v5.py --stage fetch \
  --output verification_results/dependencies_fetch001
python3 -B scripts/prepare_widget_assets.py \
  --output verification_results/widget_assets001
python3 -B scripts/prepare_dependencies_v5.py --stage probe \
  --lake "$LEAN4_ROOT/bin/lake" \
  --fetch-receipt verification_results/dependencies_fetch001/RESULT.json \
  --widget-assets-receipt verification_results/widget_assets001/RESULT.json \
  --output verification_results/dependencies_probe001
python3 -B scripts/prepare_dependencies_v5.py --stage build \
  --lake "$LEAN4_ROOT/bin/lake" \
  --fetch-receipt verification_results/dependencies_fetch001/RESULT.json \
  --widget-assets-receipt verification_results/widget_assets001/RESULT.json \
  --probe-receipt verification_results/dependencies_probe001/RESULT.json \
  --output verification_results/dependencies_build001
```

Each output directory must be new. Preserve failures. Do not rerun fetch or replace
successful receipts to work around a later build failure. A previously downloaded
exact upstream asset can be reused with `prepare_widget_assets.py --archive PATH`.

Fetch checks all nine exact public commits and applies the two disclosed mathlib
source variants in `patches/PATCH_MANIFEST.json`; it never imports proof objects.
The only prebuilt dependency files admitted before the fresh Lean build are the
20 upstream ProofWidgets JavaScript resources, including its genuine `lake.trace`.
The release archive is SHA-pinned, and no `.olean`, `.private`, `.server`, C,
object, or native library is extracted from it.

The separate probe executes exactly
`lake --no-cache --rehash build @proofwidgets/widgetJsAll`, after a Lean version
check. It does not start the 185 external Mathlib build targets. It requires all
20 JS files and the observed genuine trace mtime to remain unchanged, and checks
that no dependency Lean build directories appeared. A stale trace fails normally;
the scripts never generate a replacement trace or suppress ProofWidgets' check.
No Node/NPM source build is silently substituted.

The build stage requires that genuine successful probe and then runs 185 explicit
`+Mathlib....:olean` targets sequentially. Lake still resolves and rebuilds their
transitive dependency closure, so 185 is the boundary target count, not the number
of Lean files compiled. `--no-cache --rehash` is passed on every build invocation;
patched dependency sources are checked before and after. The scripts clear inherited
Lean lookup paths, prepend only the selected runtime bin directory, request
`LEAN_NUM_THREADS=1`, and keep temporary/cache output below the selected result
directory. This requests conservative scheduling; it does not claim a proven hard
limit on every Lake-internal native subprocess.

Continue with the release's project-build and fresh strong-audit instructions only
after `needed_dependency_closure_build_pass` is true. Those stages must use the
newly built coherent dependency products, not the historical accepted project's
`.olean` files. Full independent kernel, RAW/CI, Std3, imported-body, manuscript
scope, and final input-integrity checks remain separate required gates.
