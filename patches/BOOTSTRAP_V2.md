# Public pinned dependency bootstrap (Source002)

Use `scripts/prepare_dependencies_v2.py`; the first Source-only candidate is retained outside the final publication selection. Its only runtime delta is per-invocation Git configuration `core.autocrlf=false` and `core.longpaths=true`, preserving source bytes and Windows long paths without changing global/user Git settings.

From the repository root:

```sh
python3 -B scripts/prepare_dependencies_v2.py --stage fetch --output verification_results/dependencies_fetch001
python3 -B scripts/prepare_dependencies_v2.py --stage build --fetch-receipt verification_results/dependencies_fetch001/RESULT.json --output verification_results/dependencies_build001
```

Fetch requires all nine `.lake/packages/<name>` paths absent and never deletes existing work. Exact public URLs/commits come from `dependency-lock.json` and the verified pinned mathlib manifest. Fetch/apply success is explicitly not dependency-build or proof acceptance. The build stage starts with fresh dependency build directories and makes 185 sequential official Lake `--no-cache --rehash build +MODULE:olean` calls, covering their complete imported package-source closure. No inherited PROJECT object or old PUBLIC tree is copied. Do not run `lake update`, `cache get`, or `--old` in this source-only recipe. `LEAN_NUM_THREADS=1` is requested; strict control of internal Lake child concurrency is not claimed.

Two exact original-module replacements are listed in `PATCH_MANIFEST.json`: NNRat.Defs2080 and CircleAddChar3c58. Existing headers and upstream Apache-2.0 license in `LICENSE.mathlib` remain intact. There is no invented NNRatAux module. Runtime records genuine upstream-before and patched-after Source SHA values; public users can inspect `git -C .lake/packages/mathlib diff HEAD -- Mathlib/Data/NNRat/Defs.lean Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean`.

The original local selected dependency closure contains 3,388 package Source modules plus 1,601 official runtime Source modules. The public fresh build must establish its actual outcomes; this is not a timing/RAM upper bound. Native PROJECT building and full independent RAW/kernel/Std3/V1/V2/imported-body verification remain separate.
