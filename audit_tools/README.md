# Fresh strong audit

This entry point rechecks freshly compiled project objects. It does not read any historical workstation certificate, old PROJECT object, mixed-version adapter, or successful process transcript.

Run `scripts/build_project_v2.py` first with the published `BUILD_SOURCE_PACKET002.json`. Then use native Linux Python (including WSL):

```sh
AUDIT_PACKET=$(sha256sum audit_tools/AUDIT_SOURCE_MANIFEST.json | cut -d' ' -f1)
python3 scripts/strong_audit.py \
  --build-result /absolute/fresh_build/BUILD_RESULT.json \
  --build-source-packet BUILD_SOURCE_PACKET002.json \
  --runtime /absolute/lean-4.24.0-linux \
  --public-root /absolute/coherent_PUBLIC_objects \
  --output /absolute/new_strong_audit \
  --reviewed-audit-packet-sha256 "$AUDIT_PACKET" \
  --quiescent-inputs
```

Repeat `--public-root` if the pinned dependency objects occupy several search roots. All paths in native certificates are generated from the current checkout and current official import probe. Windows-parent fresh-build metadata is translated only to its corresponding WSL mount; the auditor itself performs Linux-native file operations.

The output directory must be new. Native auditing is serial. Each child receives a256MiB stack soft limit without changing the host-wide hard limit. Admission defaults to10GiB available RAM; `--minimum-memory-gib` may change admission but cannot go below the fixed1GiB ongoing safeguard. Only the owned child process group may be stopped. Every child has actual argv/PID/start ticks, natural wait4, monotonic time, stdout/stderr hashes and peakRSS. Failure retains its real diagnostics; there is no hidden retry or synthetic certificate.

## Exact fresh stages

1. Validate all772 fresh native build waits, current mathematical Source hashes, exact compiler/dependency lock and the complete build before/after maps. Recompile all audit tools from the shipped Lean sources, using trust0. No audit-tool object is borrowed.
2. Execute the official actual import/complete-part probe. Freeze the exact5761 module-name set and each actual ordinary/server/private part route, order and hash. Part count is derived from the genuine current complete layout, not the historical8963 split count. The native scanner still requires a complete3-part module format or complete1-part legacy format; headers and every lower complete-CI occurrence remain checked.
3. Independently execute reference and official-kernel replay for each complete canonical PUBLIC owner: Adjoint223RAW, Finite.Basic138RAW and MoebiusAction103RAW. The reference includes literal complete-global-W witnesses and structural typed names. The unchanged ownerpilot replay algorithm excludes all owner roots from its clean base, runs positive/negative controls, and compares every reachable returned ConstantInfo literally with the original. Only genuine zero phases can enter the fresh registry.
4. Execute18 fresh ownership-convex PROJECT batches. Each has separate original reference and clean-base official kernel processes. Preserve every serialized occurrence, original declaration name, structural typedName, fullCI identity, Std3/official collectAxioms controls, V1/V2 projection checks, dependency-certified base boundaries, pre-base complete-W comparison, and literal preservation of every returned baseCI. No alias or Name-toString substitution is used as typed identity. No old six/seven-prefix or split-directory adapter is used.
5. Independently scan the full772 original context and each complete PUBLIC-owner RAW context for complete reachable imported-body witnesses. This includes actual sibling proof bodies behind exported headers and every selected serialization tier. It is not a kernel replay of every declaration in Mathlib; normal pinned library dependencies remain the ordinary public proof-library boundary.
6. Recheck exact per-child output/stream identities, context input guards, every initially frozen Source/compiler/PUBLIC/runtime/object byte, and the complete object lookup namespace. Only then write `STRONG_AUDIT_RESULT.json` with fresh whole-source acceptance.

## Semantic origin and actual replay

The PROJECT RAW union is13,345 structural names/13,379 physical occurrences/34 identical physical duplicates. Semantic PROJECT origins are that union minus the exact3 canonical borrowed PUBLIC roots, giving13,342. Every one must be independently kernel-replayed. Actual PROJECT-context submission has13,343 names because ContinuousLinearMap.ring.congr_simp is additionally replayed in batch010. Its genuine Adjoint owner proof remains mandatory; it is not relabelled a PROJECT origin. All3 owner proofs and all4 body contexts remain required.

## Reviewed algorithm deltas

The10 unchanged helper/scanner files are exact copies of the accepted source algorithms; `source-provenance-authoring.json` records their source hashes. `SingleEnvironmentContext.lean` only replaces the private workstation realm test with explicit qualified physical roots. `CanonicalCompleteWitness.lean` makes that same path-policy change and takes the complete physical part count from the actual manifest. All fullCI/complete-table/duplicate/unsafe/axiom/lower-header checks remain unchanged.

`PortableOwnerKernel.lean` parameterizes the original fixed ownerpilot only over the3 listed canonical owner/count pairs. It adds the existing structural-name and CanonicalCompleteWitness reference output needed for fresh certificates, and a separate body phase using the existing complete scanner. Its kernel replay, clean-base exclusion, literal assertSame and controls are retained. Exact source diffs are shipped. These are executable meta-auditors, not new mathematical axioms or changes to any of the772 project sources.

This package was authored and AST-checked without running Lean, WSL, a compiler, the driver, a guard or any proof. A Source-only manifest is not an execution receipt. Actual fresh build/audit results and independent Source review are required before a release claims that this reproducer passed. Manuscript correspondence is documented separately and is not silently inferred from a successful process.
