# Native 4.35 migration disclosure

This Source-synchronization companion records the genuine formal014 whole-library build and closed 38-check validation campaign, with the [compact actual origin summary](verification/native435/ORIGIN_CAMPAIGN_SUMMARY.json). It describes current 4.35 Source and usable full build/replay tooling; it does not repeat 105-probe/58-group correspondence or assert full migration/manuscript acceptance.

## Exact selection

`SOURCE_MANIFEST.json` SHA256: `cb9403a0e0d062ac8e379b9dcba48c57e66b20ca0b44602986a96fa73f966f1e` (772 modules). The old accepted 4.24 reference commit `c6e933a86a6f0006f3363dc1635cbd14c926a3e6` is preserved separately. Native migration starts from source-only inputs and admits no 4.24 ABI objects.

Lean: 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

The selected `verification/native435/PROJECT_HEADERS.json` is the 512,491-byte table with SHA256 `e9aa9af8917531b4c873ed7c2c4f14346cf282916df51f6d7f805ef3aec0e1be`. It records the official Lean 4.35 implicit **meta Init** import alongside ordinary Init and the explicit Source imports, preserving actual serialized flags for all 772 rows. This corrects header metadata rather than declarations, mathematical assumptions or the `cb9403a0e0d062ac8e379b9dcba48c57e66b20ca0b44602986a96fa73f966f1e` Source freeze.

| Package | Exact Git revision |
| --- | --- |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| aesop | `4a174c490d8707121c4a9290800489f105d85e07` |
| Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

The lock, Lake manifest and actual nine checkouts must agree. No Mathlib patch is selected. ProofWidgets tracks its genuine JS/trace assets at this revision; do not use the old 20-file asset installer. Source acquisition/control results do not replace the real UI trace, dependency build or theorem build.

## Source and mathematical representation changes

The final Source integration contains reviewed import/name/coercion adaptations, explicit finite sums and inequalities, Std graph relation wrappers, two-sided bilinear nondegeneracy proofs and precise derivative/integral function-shape rewrites. Earlier proposed or failed variants are not the selected Source. Intermediate private diagnostic successes guided proof porting; their objects are excluded from the formal whole-library build. Exact per-file identity comes from the final manifest, not an early wave count.

The scoped comparisons below explain relevant API changes; they do not certify every imported definition or imply compiled cross-version equivalence.

| Change | Preserved meaning and explicit limit |
| --- | --- |
| WithLp product representation | The old type synonym becomes a wrapper with inverse `toLp`/`ofLp` maps. Under that coordinate identification, the actual p=2 product retains its Euclidean sum-of-squares norm and componentwise inner product. Explicit conversion continuity is used. No identification with an ordinary product's MAX norm, or blanket imported-library identity, is claimed. |
| UpperHalfPlane representation | The old positive-imaginary-part subtype becomes a dedicated structure. The same complex coordinate and positivity proof identify the points; both topologies are induced by that coordinate. Structure-specific constructor/continuity lemmas replace subtype-only proofs. This is not a general equivalence claim for all downstream metrics or measures. |
| MemLp and eLpNorm | Old MemLp explicitly pairs AE-strong measurability with a finite raw seminorm. New eLpNorm is infinity on non-AE-strongly-measurable functions, and new MemLp asserts its finiteness. These describe the same measurable finite-seminorm class; on that class the formulas agree, while the norm functions may differ outside it. Measurability required for Lp/triangle arguments remains derivable or separately available; it is not silently dropped. |
| Indicator proof certificates | An existing measurable-set proof is passed through `nullMeasurableSet` where the new indicator API requests it. The original set, indicator and AE L2 class are retained. |
| NoAtoms / NullSingletonClass | The relevant old predicate and the new class both assert that every singleton has measure zero. This naming/API adjustment does not assert a stronger general atomlessness property. |
| Dense continuous-linear extension | The old proof-parameter API becomes a definition branching on dense range and uniform inducing, with a zero fallback. The actual core embedding already satisfies both predicates, so the selected true branch is the same unique continuous extension; the zero fallback is not used. Definition expressions are not byte-identical. |
| Recovery005 finite instances | The original statement-level target enumeration is retained. An explicit full Product/Sum/sector dictionary matching the imported helper is related to the target by `Subsingleton.elim` on `Fintype` and transported in all four proof fields. The single fixed Kraus family, all finite ancillas, all supported complex matrices, literal partial trace and 2,400,000-heartbeat limit remain. No local instance-priority attribute from the failed003 experiment is selected. |

An intermediate same-family recovery theorem still states its original genuine ambient-Poincare premise. The final original-five endpoint must discharge the construction's gap through the original chain; this disclosure does not turn an intermediate conditional theorem into the final result.

## Backward elaboration options

The exact inventory for this manifest has **33 occurrences in 32 modules**. Every listed line sets `backward.isDefEq.respectTransparency false`. The inventory SHA256 is `de9f6960943aa721c2cc3e1032faeb1a6e4da58c7b668c593a968ff368281b7d`.

There are 25 unindented option lines without trailing `in`, and eight option lines ending in `in`. These are exact syntactic counts; indentation/line text alone is not a complete semantic scope analysis. The inventory covers the 772 PROJECT Source files, not upstream Mathlib's own options. The official option normally defaults to true; false restores stronger default-transparency matching for implicit arguments during Meta elaboration. It changes no kernel checker, trust level or axiom policy. It must not be described as disabling proof checking.

| Module | Source line(s) | Exact syntactic form |
| --- | --- | --- |
| `FractionalDimension.CarrierFineFibers` | 4 | `set_option ... false` |
| `FractionalDimension.CarrierBallBounds` | 3 | `set_option ... false` |
| `FractionalDimension.SphereNormalForm` | 3 | `set_option ... false` |
| `CarrierUnitMesh.CellDiameter` | 4 | `set_option ... false` |
| `FractionalDimension.AxisExtremal` | 3 | `set_option ... false` |
| `FractionalDimension.PhysicalMinimum` | 4 | `set_option ... false` |
| `CarrierUnitMesh.Refined` | 5 | `set_option ... false` |
| `CarrierUnitMesh.Incidence` | 3 | `set_option ... false` |
| `FractionalDimension.ActualNormalForm` | 3 | `set_option ... false` |
| `FractionalDimension.OperatorLocalized` | 5 | `set_option ... false` |
| `CarrierUnitMesh.Reachability` | 3 | `set_option ... false` |
| `FractionalDimension.ExactStabilization` | 3 | `set_option ... false` |
| `FractionalDimension.BalancedCarrierCover` | 4 | `set_option ... false` |
| `CarrierUnitMesh.BallComparisons` | 4 | `set_option ... false` |
| `FractionalDimension.SubdivisionHomology` | 5 | `set_option ... false` |
| `FractionalDimension.TannerAffinePlacement` | 4 | `set_option ... false` |
| `CarrierUnitMesh.UnitCoordinates` | 4 | `set_option ... false` |
| `FractionalDimension.WideCayleySelected` | 3 | `set_option ... false` |
| `FractionalDimension.WideSelectedWords` | 3 | `set_option ... false` |
| `FractionalDimension.LargeRadiusSphere` | 3 | `set_option ... false` |
| `FractionalDimension.SphereSmallRadii` | 4 | `set_option ... false` |
| `FractionalDimension.LargeRadiusSphereExtended` | 3 | `set_option ... false` |
| `FractionalDimension.WideMeanZeroTransfer` | 3 | `set_option ... false` |
| `FractionalDimension.WideOccurrencePowers` | 3 | `set_option ... false` |
| `FractionalDimension.PhysicalBalancedStarSpheres` | 62 | `set_option ... false in` |
| `InitialGap.PrincipalActualPeriodizedRowGreenNativeV5` | 271 | `set_option ... false in` |
| `FractionalDimension.NativeBasePresentationBoundsV1` | 4 | `set_option ... false` |
| `FractionalDimension.FixedNativeStarCompletion` | 96 | `set_option ... false in` |
| `FractionalDimension.ActualLocalizedPhysicalScale` | 87 | `set_option ... false in` |
| `FractionalDimension.SameFamilyMain` | 186, 219 | `set_option ... false in` |
| `FractionalDimension.ActualSameFamilyRecovery` | 28 | `set_option ... false in` |
| `FractionalDimension.NativeRecipeRawBoundsV1` | 81 | `set_option ... false in` |

Only the projection proof of `ActualSameFamilyRecovery` retains a listed false setting. Recovery005's four explicit enumeration transports use the official default true. The failed003 local-priority setting and unexecuted004 inferred-helper construction remain historical diagnostics, not selected repairs.

## Recorded build, campaign lineage and Source-publication boundary

Source semantic review, finite adapter controls and private diagnostic compilation remain distinct from formal acceptance. The genuine formal014 BUILD_RESULT SHA256 `fa63da442fe575d7ca3a8b768a183bb88059641b7af2ed325f0cda4c35afcefe` closed the exact `cb9403a0e0d062ac8e379b9dcba48c57e66b20ca0b44602986a96fa73f966f1e` Source manifest with all772 coherent outputs, explicit trust0, natural parent exit0 and unchanged input guards. Its single actual Lake parent took 652.56295203 monotonic seconds, reusing628 requalified same-4.35 formal outputs without compiling them again and newly compiling144 modules. It does not claim772 independently observed child waits or include earlier/dependency/audit time.

The selected current proof campaign closed with 38 genuine children: 18 reference/kernel pairs and 2 complete imported-body contexts, covering 772 PROJECT modules and the selected PUBLIC scope. It reused 18 passed proof-check waits and executed 20 new checks; 72 projection pairs were byte-equal. The selected closed receipt join is SHA256 `19185ff04374bf01c55279cc47a83b79ab4f60d953c5cd73a9dc1e74a8d33c34`. It binds all full AFTER/namespace checks and retained/final input maps. Actual scope: 13,531 unique RAW names, 13,565 occurrences, 34 exact duplicates, 13,530 semantic PROJECT roots plus 1 canonical PUBLIC borrowed root, 6,361 imported modules and 17,539 complete serialized parts, with trust0. For this resume, fresh full upfront before-guard byte revalidation is false and all checks from one invocation is false; no fresh whole-source strong-audit pass is claimed. The original proof/body/control/final-guard predicates remain unchanged. Its Windows outer wait naturally closed 0 without signals, host stop or monitor/marker error in 5,670.063 monotonic seconds; this excludes the earlier 18 checks and is not total migration time. The public full reproduction procedure is separate from that disclosed reuse lineage. The retained private 105-probe/58-group scope (82 modules, 18 Expected plus entry, 122 endpoints) is not repeated now; no current correspondence or full-migration/manuscript acceptance is asserted. The standalone Actions workflow verifies Source integrity, not a full Lean build or kernel replay. Publish a privacy-reviewed compact actual summary; report the eventual pushed head/Actions observation separately without claiming it in advance.

Use the actual checkout verifier output and actual commit-specific Actions logs for Source-integrity/synchronization observations. This document makes no claim about an unexecuted checkout check or a future Git/CI result. Do not derive new gate counts from the 4.24 baseline, Source options, diagnostic batches or Source-integrity CI. A successful Source synchronization is not whole-paper acceptance. Rebind docs and this exact option inventory if the Source manifest changes. Preserve upstream licenses/notices, the historical baseline and every actual failed receipt.
