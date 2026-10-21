# Native Lean 4.35.0 reproduction

This is the complete public native 4.35 whole-library build and strong-audit reproduction procedure, using successor Lean packet002 and driver006. Its executable predicates are unchanged. It is separate from the already closed campaign recorded in [the origin summary](verification/native435/ORIGIN_CAMPAIGN_SUMMARY.json): 38 genuine selected checks, 18 passed waits reused and 20 new checks, with all final guard bindings closed. Fresh full upfront before-guard revalidation and a single invocation for all 38 are both false for that resume; it is not a fresh whole-source strong-audit pass. The private 105-probe/58-group correspondence was not repeated for this Source synchronization, and no current correspondence/full manuscript acceptance is asserted. `ACTUAL_...` shell values below are user-supplied parameters for the real checkout, inputs and outputs. These commands are a reproduction recipe, not an executed transcript. Run on native Linux or a task-scoped WSL filesystem with Python optimization disabled.

## Exact public layout and inputs

```bash
WORK=/absolute/path/to/fresh/workspace
REPO="$WORK/repo"
RUNTIME=/absolute/path/to/lean-4.35.0-linux
TOOLS="$REPO/verification/native435/lean_audit/ported_sources002"
PRODUCER="$REPO/verification/native435/lake_producer/build_public_lake435_v3.py"
PRODUCER_PACKET="$REPO/verification/native435/lake_producer/FROZEN_PUBLIC772_LAKE435_PRODUCER_SOURCE_PACKET003.json"
PRODUCER_PACKET_SHA=5e1bc6830394bae76b193bd5758334ae6c20f18e5fbadb7c33be9b511b9e657d
DEP_PREPARE="$REPO/verification/native435/lake_producer/prepare_dependency_build_v2.py"
RUNNER="$REPO/scripts/run_phase_v5.py"
STRONG="$REPO/verification/native435/strong_driver/strong_audit435.py"
LEAN_PACKET="$REPO/verification/native435/lean_audit/FROZEN_NATIVE435_AUDIT_LEAN_SOURCE_PACKET002.json"
LEAN_PACKET_SHA=9a1089f086f3165937f000332dd7fa1c4274d00d4fc7a9109127a651b49bd97a
DRIVER_PACKET="$REPO/verification/native435/strong_driver/FROZEN_NATIVE435_STRONG_AUDIT_DRIVER_SOURCE_PACKET006.json"
DRIVER_PACKET_SHA=d927fee9eb4a750af5881b54d88c97b6595ec2a7e361f86d481df5631ae4b21e
HEADERS="$REPO/verification/native435/PROJECT_HEADERS.json"
```

The setup adapters require an existing absolute WORK directory and the clean repository strictly below it, as shown above. Bootstrap/setup output directories must be fresh siblings of the repository within WORK, never the workspace itself. Runtime and archive are explicit read-only inputs.

The selected `verification/native435/PROJECT_HEADERS.json` is the 512,491-byte table with SHA256 `e9aa9af8917531b4c873ed7c2c4f14346cf282916df51f6d7f805ef3aec0e1be`. It records the official Lean 4.35 implicit **meta Init** import alongside ordinary Init and the explicit Source imports, preserving actual serialized flags for all 772 rows. This corrects header metadata rather than declarations, mathematical assumptions or the `cb9403a0e0d062ac8e379b9dcba48c57e66b20ca0b44602986a96fa73f966f1e` Source freeze. The distribution must include those exact `PROJECT_HEADERS.json` bytes, pinned in the public Source selection and release manifest. It is an explicit metadata input, not an old-version header table. The strong driver checks it against the current manifest and actual serialized headers. An omitted header file is an incomplete reproduction payload.

Public mapping preserves every selected packet and payload byte, with the original relative `file_pins`. Relocation by an exact copy does not change a file or packet SHA256. Rewriting a packet, Source or relative layout requires a new review and selection; do not reuse these hashes for changed bytes. Verify the actual final public selection before using these values.

Freeze Source, runtime and all lookup roots while each guarded phase is active. Use task-local HOME, tmp and cache. No `lake update`, precompiled cache download, previous 4.24 binary or project object is admitted. This procedure acquires Git Sources, not build products.

## Portable clean bootstrap and exact dependency acquisition

The selected `bootstrap_source435.py`, `prepare_dependencies435.py` and adjacent `portable_setup_common435.py` are copied byte-for-byte from the reviewed setup002 packet. Its isolated offline source-only positive control and four negative controls actually completed. That adapter evidence does not certify a theorem build, the optional HTTPS route or the final release tree. They use explicit Linux workspace/repository/runtime/output arguments; neither depends on a private hardcoded path. Python3.9 or later, Git and the selected official runtime are required. The scripts do not download a runtime or write to an older baseline.

The bootstrap first verifies exact772 current manifest/Source paths and bytes, the unpatched435 lock/toolchain/library trust0 text, absence of inherited PROJECT/native objects and empty dependency checkout root. It authenticates the explicit official runtime archive SHA and the same43 executable/shared-library/symlink entries used by the original bootstrap. This is not a claim to hash all runtime Source/olean members; later full build/audit guards cover the complete actual runtime. It launches only genuine `lean --version` and `lake --version` children. Its result has schema `FRESH_NATIVE435_SOURCE_MIGRATION_BOOTSTRAP_V1` and never claims a compiler/replay pass.

```sh
BOOTSTRAP_SCRIPT="$REPO/scripts/native435/bootstrap_source435.py"
SETUP_SCRIPT="$REPO/scripts/native435/prepare_dependencies435.py"
COMMON_SHA=7342de942161bf3f7a553568f0566bb8a018f754876b7fc855b7e09a54f14fb6
BOOTSTRAP_SOURCE_SHA=875de8f8afe4c25f736c7dcfcbf70d402f525ab39feb777574c2e2be7585c711
SETUP_SOURCE_SHA=d690ae496a77fd57530076dac3914366b5088fea58d8541f6c0725011297dc44
SOURCE_MANIFEST_SHA=ACTUAL_CURRENT_SOURCE_MANIFEST_SHA256
DEPENDENCY_LOCK_SHA=ACTUAL_CURRENT_DEPENDENCY_LOCK_SHA256
ARCHIVE=/absolute/path/to/lean-4.35.0-linux.tar.zst
# Official archive:594481375 bytes, SHA256:
#7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d
python3 -B "$BOOTSTRAP_SCRIPT" --workspace-root "$WORK" --repository "$REPO" \
  --runtime "$RUNTIME" --runtime-archive "$ARCHIVE" --output "$WORK/bootstrap001" \
  --source-manifest-sha256 "$SOURCE_MANIFEST_SHA" --dependency-lock-sha256 "$DEPENDENCY_LOCK_SHA" \
  --reviewed-source-sha256 "$BOOTSTRAP_SOURCE_SHA" --reviewed-common-sha256 "$COMMON_SHA" \
  --authorized-once
```

Keep `NATIVE435_DEPENDENCY_PIN_PLAN.json` and `OFFICIAL435_RUNTIME_MEMBER_EXPECTATIONS.json` adjacent to the scripts at their selected packet bytes. The expectation rows are fixed data derived from the previously authenticated exact official archive, rather than a newly asserted runtime PASS. A changed script, helper or expectation file needs a new reviewed selection, not a reused old SHA.

Dependency acquisition has two explicit alternatives; choose one in a fresh tree:

```sh
# Ordinary public HTTPS Git, fixed commits, no lake update/cache get:
python3 -B "$SETUP_SCRIPT" --workspace-root "$WORK" --repository "$REPO" \
  --output "$WORK/dependency_setup001" --mode https \
  --dependency-lock-sha256 "$DEPENDENCY_LOCK_SHA" \
  --reviewed-source-sha256 "$SETUP_SOURCE_SHA" --reviewed-common-sha256 "$COMMON_SHA" \
  --authorized-once
# OR exact genuine local depth1 Git bundles plus their real shallow-boundary files:
python3 -B "$SETUP_SCRIPT" --workspace-root "$WORK" --repository "$REPO" \
  --output "$WORK/dependency_setup001" --mode bundles \
  --bundle-manifest /absolute/path/to/PINNED_GENUINE_SHALLOW_GIT_BUNDLES435_V2.json \
  --bundle-manifest-sha256 ACTUAL_BUNDLE_MANIFEST_SHA256 \
  --dependency-lock-sha256 "$DEPENDENCY_LOCK_SHA" \
  --reviewed-source-sha256 "$SETUP_SOURCE_SHA" --reviewed-common-sha256 "$COMMON_SHA" \
  --authorized-once
```

Every package begins absent. Both modes execute genuine exact-revision Git fetch/checkout/fsck/HEAD/tree/remote/status/tracked-file checks and a Source inventory. HTTPS fetches depth1 from the fixed public upstream. The offline mode validates all nine bundle bytes, original actual acquisition waits and the exact genuine single-revision shallow boundary before import; it does not pretend the bundle contains complete history. Each owned Git child has a bounded timeout and identity-checked process-group cleanup. Any failure retains a false result and the original waits; retry uses a new tree/output, never silent overwrite. The setup result deliberately retains the existing schema `LEAN435_EXACT_OFFLINE_DEPENDENCY_SOURCE_SETUP_RESULT_V1` for downstream compatibility; `acquisition_mode` and `method` truthfully distinguish HTTPS from bundles. No Lake/build/cache/NPM/patch command is executed. ProofWidgets' tracked JS and real trace are inventoried as Source, not declared UI-qualified.

Before the dependency launcher, execute and close the genuine current ProofWidgets trace probe. Its exact expected native argv is `[RUNTIME/bin/lake, --no-cache, --rehash, build, @proofwidgets/widgetJsAll]`; do not insert `--fail-fast` or an `/usr/bin/env` prefix into that argv because the current helper authenticates it exactly. Use a reviewed V5 build SPEC with `name=widget_probe001`, `cwd=REPO`, that argv, and allowed env keys `PATH=RUNTIME/bin:/usr/bin:/bin`, `LEAN_NUM_THREADS=1`, `LEAN_ABORT_ON_PANIC=1`. Set task-local HOME/XDG_CONFIG_HOME in the environment of the V5 invocation, not unsupported SPEC.env keys. V5 itself assigns workspace-local tmp/cache and removes inherited Lean lookup variables. Record its real job under `WORK/jobs/widget_probe001`; an untested tracked trace alone is insufficient.

```sh
# UI_SPEC is an explicit reviewed JSON SPEC with exactly the above fields.
HOME="$WORK/dependency_setup001/environment/home" \
XDG_CONFIG_HOME="$WORK/dependency_setup001/environment/config" \
python3 -B "$RUNNER" --native --workspace-root "$WORK" "$UI_SPEC"
```

Required completed inputs before the following compiler phases are the genuine setup result, genuine UI probe job, selected current Source-manifest SHA and bootstrap result. Their actual success is checked by the downstream launchers rather than filled by hand.

## Build the current external dependency boundary

The launcher records a real `lake env` probe and once-only before guard, then emits the real compiler SPEC. It derives the complete external target list from the current manifest. The compiler command is one `lake --no-cache --rehash --fail-fast build +MODULE:olean ...` invocation; the launcher does not fabricate separate waits per target. Official dependency configuration is preserved; no unmeasured dependency trust0 claim is added.

```sh
DEP_OUT="$WORK/required_dependency_closure001"
DEP_SOURCE_SHA=1ab7cd4d5c97272fc42865c1111e39f18533142a45e28e37d2769dabf1f6e61d
SOURCE_MANIFEST_SHA=ACTUAL_CURRENT_SOURCE_MANIFEST_SHA256
SETUP_RESULT="$WORK/dependency_setup001/RESULT.json"
SETUP_RESULT_SHA=ACTUAL_GENUINE_SETUP_RESULT_SHA256
UI_JOB="$WORK/jobs/widget_probe001"
python3 -B "$DEP_PREPARE" --action prepare --repository "$REPO" --runtime "$RUNTIME"   --output "$DEP_OUT" --source-manifest "$REPO/SOURCE_MANIFEST.json"   --source-manifest-sha256 "$SOURCE_MANIFEST_SHA" --setup-result "$SETUP_RESULT"   --setup-result-sha256 "$SETUP_RESULT_SHA" --ui-probe-job "$UI_JOB"   --reviewed-source-sha256 "$DEP_SOURCE_SHA" --name required_dependency_closure001   --lean-num-threads 1 --root-confirmed-safe-boundary
python3 -B "$RUNNER" --native --workspace-root "$WORK" "$DEP_OUT/LAKE_BUILD_SPEC.json"
python3 -B "$DEP_PREPARE" --action close --repository "$REPO" --runtime "$RUNTIME"   --output "$DEP_OUT" --actual-job "$WORK/jobs/required_dependency_closure001"   --reviewed-source-sha256 "$DEP_SOURCE_SHA" --root-confirmed-safe-boundary
```

The selected Source bytes must really have the given SHA. If the public launcher is changed, review and select a new Source identity instead of retaining this value. A failed or resource-stopped closure is not an accepted dependency result.

## Whole772 project build: one honest official Lake parent

The first attempt requires PROJECT ordinary/server/private objects absent in every actual lookup root. The producer guards the complete Source/runtime/dependency namespace. A later attempt can admit only explicit prior ordinary rc0/1 results from this same native 4.35 migration, with unchanged current module Source, complete parts and traces and honest original wait/guard provenance. No 4.24 objects are admitted. Changed-Source/unqualified PROJECT artifacts must be quarantined at a real safe boundary; do not delete validated dependencies or silently trust an arbitrary cache.

```sh
BUILD_OUT="$WORK/full_native435_library001"
BOOTSTRAP="$WORK/bootstrap001/RESULT.json"
BOOTSTRAP_SHA=ACTUAL_SOURCE_ONLY_MIGRATION_RESULT_SHA256
DEP_RESULT_SHA=ACTUAL_CLOSED_DEPENDENCY_RESULT_SHA256
python3 -B "$PRODUCER" --action prepare --repository "$REPO" --runtime "$RUNTIME"   --output "$BUILD_OUT" --producer-packet "$PRODUCER_PACKET"   --reviewed-producer-packet-sha256 "$PRODUCER_PACKET_SHA"   --source-manifest-sha256 "$SOURCE_MANIFEST_SHA"   --dependency-build "$DEP_OUT/RESULT.json" --dependency-build-sha256 "$DEP_RESULT_SHA"   --initial-source-only-migration "$BOOTSTRAP"   --initial-source-only-migration-sha256 "$BOOTSTRAP_SHA"   --name full_native435_library001 --lean-num-threads 1 --root-confirmed-safe-boundary
python3 -B "$RUNNER" --native --workspace-root "$WORK" "$BUILD_OUT/LAKE_BUILD_SPEC.json"
python3 -B "$PRODUCER" --action close --repository "$REPO" --runtime "$RUNTIME"   --output "$BUILD_OUT" --producer-packet "$PRODUCER_PACKET"   --reviewed-producer-packet-sha256 "$PRODUCER_PACKET_SHA"   --actual-job "$WORK/jobs/full_native435_library001" --root-confirmed-safe-boundary
```

Default actual command tail is `lake --no-cache --rehash --fail-fast build FractalSaturation`. `--collect-independent-errors` on prepare omits only `--fail-fast`; the result records that choice. It collects independent porting errors and does not waive them. Final acceptance still requires the complete coherent target's real exit0, all 772 output/Source identities, explicit project trust0, unchanged inputs and no resource/monitor stop. The result schema is `FRESH_PUBLIC772_LAKE_PROJECT_BUILD_RESULT_V2_LEAN435`. Its real single parent wait must not be relabelled as772 individually observed child waits.

A deliberate later Source repair requires a refreshed, explicitly selected Source manifest and a fresh output. Repeated `--prior-attempt CLOSED_RESULT SHA256` may qualify prior same 4.35 outputs under the producer's exact contract. It is not a permission to import old-version objects or accept a failed final whole build.

## Discovery, independent freeze and complete acceptance

These stages use the genuine current whole-build result. The selected project header table must include the official implicit meta Init entry and be checked against actual serialized headers, not only plain Source import lines. No old RAW/owner/part count is an input substitute. For this strong-controller process use TMPDIR/TMP/TEMP="$WORK/tmp" and XDG_CACHE_HOME="$WORK/cache"; do not override HOME. The separate genuine UI probe above retains its existing reviewed task-local HOME invocation.

```sh
BUILD_RESULT_SHA=ACTUAL_CLOSED_CURRENT_WHOLE_RESULT_SHA256
mkdir -p "$WORK/tmp" "$WORK/cache"
export TMPDIR="$WORK/tmp" TMP="$WORK/tmp" TEMP="$WORK/tmp" XDG_CACHE_HOME="$WORK/cache"
CACHE_ADVICE=()  # Optional; off by default.
# CACHE_ADVICE=( --task-clean-input-cache )
HEADERS="$REPO/verification/native435/PROJECT_HEADERS.json"
COMMON=( --repository-root "$REPO" --runtime "$RUNTIME" --project-headers "$HEADERS"
  --lean-source-root "$TOOLS" --lean-source-packet "$LEAN_PACKET"
  --reviewed-lean-source-packet-sha256 "$LEAN_PACKET_SHA"
  --driver-source-packet "$DRIVER_PACKET" --reviewed-driver-source-packet-sha256 "$DRIVER_PACKET_SHA"
  --build-source-packet "$PRODUCER_PACKET" --reviewed-build-source-packet-sha256 "$PRODUCER_PACKET_SHA"
  --build-result "$BUILD_OUT/BUILD_RESULT.json" --reviewed-build-result-sha256 "$BUILD_RESULT_SHA"
  --minimum-memory-gib 2 --max-batch-modules 48 --quiescent-inputs )
python3 -B "$STRONG" "${COMMON[@]}" "${CACHE_ADVICE[@]}" --stage discover --output "$WORK/discovery001"
# Stop here for independent review and explicit selection of the genuine discovery SHA.
DISCOVERY_SHA=ACTUAL_INDEPENDENTLY_REVIEWED_DISCOVERY_SHA256
python3 -B "$STRONG" "${COMMON[@]}" "${CACHE_ADVICE[@]}" --stage freeze --output "$WORK/freeze001"   --discovery-result "$WORK/discovery001/DISCOVERY_RESULT.json"   --reviewed-discovery-result-sha256 "$DISCOVERY_SHA"
# Independently select the actual frozen typed contract before acceptance.
CONTRACT_SHA=ACTUAL_INDEPENDENTLY_SELECTED_CONTRACT_SHA256
python3 -B "$STRONG" "${COMMON[@]}" "${CACHE_ADVICE[@]}" --stage accept --output "$WORK/acceptance001"   --discovery-result "$WORK/discovery001/DISCOVERY_RESULT.json"   --reviewed-discovery-result-sha256 "$DISCOVERY_SHA"   --frozen-scope-contract "$WORK/freeze001/FROZEN_SCOPE_CONTRACT.json"   --reviewed-frozen-scope-contract-sha256 "$CONTRACT_SHA"
```

The optional `CACHE_ADVICE=( --task-clean-input-cache )` selection is disabled in the commands above unless explicitly enabled. Driver006 then requires Linux POSIX_FADV_DONTNEED support and issues read-only advice only after the complete original streaming SHA or successful strict-UTF8, universal-newline JSON read/parse. Exact resolved repository/runtime content files qualify at any size; other files qualify only at least8MiB inside the selected BUILD_RESULT.parent.parent, a non-root task enclosing the repository. The same still-open fd, its /proc target and regular-file identity are checked around advice; errors fail closed. These checks do not establish a new guarantee for every race during a preceding read. No file bytes or proof objects are changed, no VM/global-cache/sysctl/swap setting is changed, and no signals are sent by the hint. Dirty or retained pages need not be released; parsed Python JSON and Lean heap are not reclaimed by this mechanism. Host-commit recovery, peak-memory bounds and speedup are not promised. Keep the unchanged guards, monitors, floors and actual receipt requirements.

Verify the selected producer's actual result basename before filling these commands; it is fixed by its interface, not a generic convention. The current producer writes `BUILD_RESULT.json`.

On native Linux the strong driver directly manages one child at a time. Each has its own session/process group and at least256MiB child-only stack capacity. Do not wrap this entire controller in V5: V5's single-session scope differs from the strong controller's child-session contract. On Windows use the separately reviewed cooperative outer monitor with `--host-stop-marker` at a fresh E-backed path; the host monitor only requests stop through that marker. Keep all Source/lookup writers frozen. Any requested resource stop or monitor error prevents acceptance even if an underlying child happens to return0.

The current owner tool requires each discovered owner's full RAW inventory to be fully owned and free of masked/duplicate roots; it fails closed if a new recursive-boundary adaptation is required. Structural borrowed names must round-trip through the unchanged string-only CFG interface or fail closed. Zero discovered owners currently require a reviewed PROJECT official-control successor before acceptance. None of these limits permits dropping a root or module.

## Source synchronization, separate semantics and integrity CI

Do not infer semantic equivalence or manuscript acceptance from kernel replay or typeclass elaboration. The retained private correspondence materials concern 58 claim groups in 82 mapped Source modules, 18 Expected probes plus AllExpected, 105 literal checks and 122 endpoint roots. These checks are not repeated in this user-authorized Source synchronization, and no current 105-probe/58-group acceptance is asserted. They are not commands or acceptance prerequisites silently added to this public recipe. A Source review is distinct from execution, and a byte/fingerprint comparison is not a manuscript proof. The scoped imported-definition and elaboration disclosures remain in the migration notes; this Source publication makes no blanket cross-version definition or ConstantInfo identity claim.

For Source synchronization, stage Source-only files, the actual current manifests/lock/selected public packets, a scoped compact summary of genuinely closed build/campaign results and upstream licenses. Fill the tracked `NATIVE435_PUBLIC_VERIFICATION_SOURCE_SELECTION.json` with repository-relative roles `lean_audit`, `lake_producer`, `strong_driver`. It binds all 15 Lean tools and selected producer/driver entry Sources. Regenerate `RELEASE_MANIFEST.json` after the final docs/results; it excludes its own hash. No whole-paper or full-migration acceptance is created by this stage. Run:

```sh
python3 -B scripts/verify_source_manifest.py --release-manifest
```

The verifier must be the selected435 implementation. Record actual selected Source/packet/lock/tracked-file checks and a genuine fresh-checkout verification separately. The standalone workflow runs this Source-integrity check only: it does not compile Lean or execute the full proof campaign. Observe the actual Actions head/event/result after synchronization and report it externally; these command shapes assert no future CI success, remote commit or complete migration/manuscript acceptance.

The selected setup002 helper rejects lexical parent traversal and a supposedly fresh output equal to its existing workspace. The stager installs exactly that reviewed helper; do not mix the historical setup001 helper into the selected directory. Preserve all upstream license/notice files and the old 4.24 branch or tag. Final documentation, Source selection and release manifest must be mutually consistent before publishing.
