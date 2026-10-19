# Lean formalization for non-integer saturation

This repository contains the exact 772-module Lean source selection for the fractional-dimensional quantum-code construction. The entry module is `FractalArticle.AllConclusions`. All 772 original source files are preserved byte for byte; `SOURCE_MANIFEST.json` records the complete module/import graph and SHA-256 hashes.

## Scope

The final same-family existence theorem has the hypothesis `beta > 2`. The uniform spectral gap is obtained inside the construction. The companion CPTP theorem concerns erasure recovery. The article's geometric upper bounds retain their stated geometric and distance hypotheses.

The final declarations are [`exists_same_original_quantum_family`](src/FractionalDimension/OriginalFiveSameFamilyV1.lean) and [`exists_same_original_quantum_family_cptp`](src/FractionalDimension/OriginalFiveSameFamilyCPTPV1.lean). Inspect the exact hypotheses and conclusions in those Lean statements.

The fresh local source build, replay in separate environments using the same official Lean kernel, complete imported proof-body checks, and final input guards have passed for the pinned Lean statements. Correspondence to the article remains a separate private audit scope. The fresh-run evidence below identifies the actual completed producer receipts.

## Fixed inputs

- Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
- Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, with eight further exact package pins in `dependency-lock.json` and `lake-manifest.json`.
- Two disclosed Mathlib source patches: `Mathlib.Data.NNRat.Defs` and `Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar`. See `patches/README.md`, the exact patch hashes, and the upstream Mathlib license.

This is a reproducible Lean 4.24.0 baseline. Later releases contain kernel and runtime soundness fixes; see the official [4.33.0 kernel notes](https://lean-lang.org/doc/reference/latest/releases/v4.33.0/) and [4.34.1 upgrade recommendation](https://lean-lang.org/doc/reference/latest/releases/v4.34.1/). Same-version kernel replay does not provide implementation independence or rule out defects fixed in later kernels. No Lean 4.35 or separate-kernel verification is asserted by this baseline.

Do not replace the locked inputs with current dependency versions. Do not copy old project `.olean` files into a verification directory. Build patched dependencies coherently before building their importers.

## Selected reproduction route and retained baselines

Clone the repository and select the actual official Linux 4.24.0 distribution before following either recipe:

```sh
git clone https://github.com/Imine20/Lean_formalization_for_non-integer_saturation.git
cd Lean_formalization_for_non-integer_saturation
REPO="$(pwd -P)"
RUNTIME=/absolute/path/to/official/lean-4.24.0-linux
LEAN4_ROOT="$RUNTIME"
```

For a private repository, use an authorized GitHub account through your normal credential manager or SSH setup. Keep credentials out of the commands. The dependency documentation's `LEAN4_ROOT` and the project/auditor's `RUNTIME` must identify the same official pinned Linux distribution.

Use `CURRENT_DEPENDENCY_REPRODUCTION.md` for the current v5 fresh-source -> pinned JS -> actual UI probe -> 185-boundary dependency build. `CURRENT_DEPENDENCY_REPRODUCTION_V5.md` also documents read-only qualification of relocated source-only checkouts. Continue with the single complete Lake producer and strong auditor below after the dependency-build receipt succeeds.

The current project entry points are `scripts/public_lake/build_public_lake.py` and `scripts/strong_lake/strong_audit_v2.py`. The original `audit_tools/README.md`, `scripts/strong_audit.py`, native build v1/v2 packets, earlier bootstrap versions, and `MERGE_FRESH_DEPENDENCIES*.md`/merger scripts are retained baseline or development material. Their immutable bytes document the reviewed algorithms and previous producer interfaces. The selected workflow uses the nine actual Lake package roots directly, in the captured lookup order; its commands are the ones below. The baseline packet README remains byte-identical because its hash is part of the selected audit-source closure.

## Build the complete project once

The selected producer runs one official `lake --no-cache --rehash build FractalSaturation`. The library target explicitly contains all 772 modules and uses `--trust=0`. It verifies initial PROJECT-object absence, all final source/object identities, actual lookup roots, and complete before/after input guards. Its receipt honestly records one full-library Lake parent; it makes no per-module compiler PID or timing claim.

The selected source packets are installed byte for byte under `scripts/public_lake/` and `scripts/strong_lake/`. The explicit repository argument makes the same reviewed sources usable in a fresh checkout.

```sh
python3 -B scripts/public_lake/build_public_lake.py \
  --repository "$REPO" --runtime "$RUNTIME" \
  --dependency-build "$REPO/verification_results/dependencies_build001/RESULT.json" \
  --producer-packet "$REPO/scripts/public_lake/FROZEN_LAKE_BUILD_SOURCE_PACKET001.json" \
  --reviewed-producer-packet-sha256 19b68c9c53f802e33deac5756041299204d87fa7e77d320e5a633da579b153a5 \
  --output "$REPO/verification_results/project_lake001" \
  --quiescent-dependencies --authorized-full-local-build
```

The producer captures the real Lake lookup order. Quiescence means that no other job writes the selected sources, runtime, dependencies, or project build tree during the build and audit.

## Run the complete strong audit

After the complete Lake build succeeds, run the adapter with all nine PUBLIC roots in the genuine lookup order recorded by `BUILD_RESULT.json`. The following command reads that closed metadata and supplies the ordered arguments; it starts the actual auditor and propagates its exit status.

```sh
python3 -B - "$REPO" "$RUNTIME" <<'PY'
import json, pathlib, subprocess, sys
repo = pathlib.Path(sys.argv[1]).resolve()
runtime = pathlib.Path(sys.argv[2]).resolve()
build = repo / 'verification_results/project_lake001/BUILD_RESULT.json'
record = json.loads(build.read_text(encoding='utf-8'))
assert record['all772_fresh_Lake_build_pass'] is True
project = pathlib.Path(record['project_object_root']).resolve()
runtime_lib = runtime / 'lib/lean'
public = [pathlib.Path(p).resolve() for p in record['actual_lookup_roots']
          if pathlib.Path(p).resolve() not in (project, runtime_lib)]
assert len(public) == len(set(public)) == 9
args = [sys.executable, '-B', str(repo / 'scripts/strong_lake/strong_audit_v2.py'),
        '--repository-root', str(repo), '--runtime', str(runtime),
        '--build-result', str(build),
        '--build-source-packet', str(repo / 'scripts/public_lake/FROZEN_LAKE_BUILD_SOURCE_PACKET001.json'),
        '--reviewed-build-source-packet-sha256', '19b68c9c53f802e33deac5756041299204d87fa7e77d320e5a633da579b153a5',
        '--producer-adapter-source-packet', str(repo / 'scripts/strong_lake/FROZEN_LAKE_STRONG_PRODUCER_ADAPTER_SOURCE_PACKET002.json'),
        '--reviewed-producer-adapter-packet-sha256', '1dbee47ca8c4f87254bc734080091587736e6d27e43bd46647e9038deee56eaa',
        '--reviewed-audit-packet-sha256', 'adcbdcbd2711063f1102f2893ad6df943b0dc452a444ce73e3b6d18a30eb66d9',
        '--output', str(repo / 'verification_results/strong_audit001'), '--quiescent-inputs']
for path in public:
    args += ['--public-root', str(path)]
raise SystemExit(subprocess.call(args))
PY
```

The auditor freshly compiles its tools and executes three PUBLIC-owner and eighteen PROJECT original-reference/kernel pairs, followed by four complete imported-body contexts. It retains original structural names, all RAW occurrences and duplicates, full ConstantInfo identity, complete global witnesses, literal base retention, Std3, V1/V2, and positive/negative controls. The final input and lookup-namespace guards must pass.

The fixed scope is 772 PROJECT modules, 13,379 RAW occurrences, 13,345 unique roots, and 34 exact duplicates. Semantic PROJECT origins are 13,342 plus three canonical borrowed roots. PROJECT-context kernel submissions are 13,343 because one independently owner-certified borrowed root is also replayed there. Complete imported module names remain 5,761; the physical serialized-part count is determined from the actual official headers and complete part inventory.

## Current fresh-run evidence

| Evidence | Current fresh-run result |
| --- | --- |
| Complete official Lake project build | Passed: 772 fresh modules, official Linux Lean 4.24.0, `--trust=0` |
| All 21 reference/kernel components | Passed: 3 PUBLIC-owner + 18 PROJECT pairs; original names, same official kernel |
| All four complete imported-body contexts and final guards | Passed: primary + 3 owners; 5,761 imported modules; 8,963 actual complete serialized parts |
| Measured monotonic parent windows | Lake 3705.813 s; strong audit 3426.156 s; separate actual waits, no cross-clock subtraction |
| Public evidence summary | [`verification/LOCAL_VERIFICATION_SUMMARY.json`](verification/LOCAL_VERIFICATION_SUMMARY.json); component and receipt SHA-256 identities |
| Source-only release manifest and fresh-checkout CI | See `RELEASE_MANIFEST.json` for the exact payload and [Actions](https://github.com/Imine20/Lean_formalization_for_non-integer_saturation/actions/workflows/source-integrity.yml) for per-commit clean-checkout source-integrity results |
| Final commit/release | Consult [Git history](https://github.com/Imine20/Lean_formalization_for_non-integer_saturation/commits/HEAD/); no commit/release pass is asserted by these local receipts |
| Manuscript correspondence | Separate/private scope; these local receipts do not assert a new full-manuscript audit |

## Resource use

The local verification uses Linux under WSL on a Windows host with approximately 32 GiB RAM. The Lake producer requests `LEAN_NUM_THREADS=1`; it does not claim a hard limit on Lake-internal compiler concurrency. The strong auditor runs its proof children serially, with a child-only 256 MiB stack and its stated memory safeguards. Linux `MemAvailable` differs from Windows commit availability. Lean's `-M` option is a compiler allocation setting, not an operating-system RSS cap. Measured parent elapsed times are recorded in the evidence table and verification summary. Symbolic Lean checking uses the CPU. A Linux filesystem is generally better suited to the many small files in this workflow. A Windows NTFS checkout exposed through `/mnt/<drive>` is a compatibility route, not a performance recommendation; use measured timings for the actual host and filesystem.

## License

Bundled Mathlib patch files retain their upstream license, provided in `patches/LICENSE.mathlib`. This repository does not infer or grant a license for the project's original source files.
