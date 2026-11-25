# Manuscript theorem correspondence

This index maps selected results in `C_final.tex` (2026-11-25, SHA-256
`8e788e4d2932debc8ad383b875ec91e0fdcdba863cd463a3fa4621dc930c9036`)
to the Lean declarations in the [reviewed source revision](https://github.com/Imine20/Lean_formalization_for_non-integer_saturation/tree/9c1f48a16ecfa912283fcf74b5ec3bd96cadfe0c).
Use the LaTeX labels to locate claims if theorem numbering changes. Each Lean
link points to the owning module. The entry import is `FractalArticle.AllConclusions`.

## Theorem 1.2(1) with $h=2$ and $\beta>2$

The main endpoint is
[`FractionalDimension.NativeSameFamilyRawLDPCV1.exists_same_original_quantum_family_with_raw_LDPC`](src/FractionalDimension/OriginalFiveSameFamilyRawLDPCV1.lean#L21).
Its only premise is $2<\beta$. Its existential witnesses specify one binary
CSS family, its matrices, and its native generating presentation. The proof
includes the uniform gap needed for the construction via
[`GraphInterpolation.ConcreteSchreierFiveGapV1.exists_original_uniform_schreier_gap`](src/GraphInterpolation/ConcreteSchreierFiveGapV1.lean#L57).
This specialization covers both integer and noninteger $\beta>2$.

| Manuscript claim | Lean correspondence |
| --- | --- |
| Theorem 1.2(1), `thm:saturation`, `eq:parameters`, `eq:main-saturation` | [`FractionalDimension.ActualParameterScales.Consequences`](src/FractionalDimension/ActualParameterScales.lean#L44) gives $n=\Theta(L^\beta)$, $k=\Theta(L^{\beta-2})$, $d=\Theta(L^{\beta-1})$, and $kd^{2/(\beta-1)}=\Theta(n)$ on the same family. The second equality $d^{\beta/(\beta-1)}=\Theta(n)$ follows from `distance_theta` and `size_theta` by taking the positive real power. The odd subdivision lengths follow from [`FractionalDimension.CarrierGeometry.SubdivisionData.length_odd`](src/FractionalDimension/CarrierGeometry.lean#L34). |
| Theorem 1.2 geometry, `eq:balls`, and Proposition 6.11, `sat:prop:minimum-dimension` | [`FractionalDimension.SameFamilyMain.NativeGeometry`](src/FractionalDimension/SameFamilyMain.lean#L44) and [`FractionalDimension.SameFamilyMain.JointConclusions`](src/FractionalDimension/SameFamilyMain.lean#L99) give connectivity, diameter $\Theta(L)$, two-sided ball bounds at every physical vertex through the diameter, and intrinsic dimension $\beta$ both for the native presentation and as the minimum over connected generating presentations. The Lean ball estimates are stated at integer radii. For real $r\ge 1$, a unit-edge graph ball has the same vertices at $\lfloor r\rfloor$, with $\lfloor r\rfloor\ge r/2$. The minimum-dimension conclusion here applies to this constructed family. |
| Theorem 1.2 specified LDPC list | The main endpoint's [`FractionalDimension.NativeSameFamilyRawLDPCV1.RawNativeLDPCBounds`](src/FractionalDimension/NativeRecipeRawBoundsV1.lean#L52) applies to the actual indexed list, including multiplicities. It bounds support weights and per-qubit participation uniformly. The final displayed row-count inequality bounds the added rows relative to the base list. |
| The ordinary full-code parameters in Theorem 1.2 | [`FractionalDimension.SameFamilyQuantum.physical_dimension_eq_pow_encoded` and `quantum_distance_eq_ordinary`](src/FractionalDimension/SameFamilyQuantum.lean#L23-L42) identify the complex codespace dimension $2^k$ and the ordinary mixed-Pauli minimum distance for the same CSS matrices. The ceiling expression in the construction is a certified lower bound for the attained ordinary distance. |
| Erasure recovery on the constructed family | [`FractionalDimension.OriginalFiveSameFamilyCPTPV1.exists_same_original_quantum_family_cptp`](src/FractionalDimension/OriginalFiveSameFamilyCPTPV1.lean#L19) includes the quantitative conclusions and a complex-linear CPTP recovery for each erased region of size below the ordinary distance, with all finite reference systems quantified after the recovery choice. To add recovery to the very family selected by the raw-list endpoint, apply [`FractionalDimension.ActualSameFamilyRecovery.familyRecovery`](src/FractionalDimension/ActualSameFamilyRecovery.lean#L151) to its matrices and logical-sector witnesses. |

The Lean construction uses a congruence tower, spectral amplification, local
product-expanding codes, Tanner subdivision, and a physical carrier
presentation. Its generator and local-code witnesses are selected internally.
This gives a construction of the stated specialization with the same types of
parameters and geometry. A literal identification with all witness choices of
the manuscript's Golowich–Kaufman construction would require an additional
comparison.

| Manuscript construction step | Lean declarations |
| --- | --- |
| Scales and congruence quotients, `sec:scales`, `sec:seed-data` | [`FractionalDimension.GammaConstructionData.recipe_nonempty`](src/FractionalDimension/GammaConstructionData.lean), [`FractionalDimension.CanonicalCongruenceQuotient.canonicalEquiv`](src/FractionalDimension/CanonicalCongruenceQuotient.lean), and [`FractionalDimension.KPConstructionRows.witness_nonempty`](src/FractionalDimension/KPConstructionRows.lean). |
| CSS seed and subdivision, `eq:seedmat`, `eq:submat`, `eq:subparameters` | [`FractionalDimension.TannerSubdivision.seed_matrices_commute`](src/FractionalDimension/TannerSubdivisionDimension.lean#L21), [`FractionalDimension.TannerSubdivision.exactXHomologyEquiv` and `exactZHomologyEquiv`](src/FractionalDimension/TannerSubdivisionEquiv.lean), and [`FractionalDimension.KPLocalRows.LocalRows.subdivided_distance_transfer`](src/FractionalDimension/TannerSubdivisionDistance.lean#L24). |
| Physical checks and the star presentation, `lem:star`, `eq:balls` | [`FractionalDimension.SubdivisionStarGraph.starPresentation_graph`](src/FractionalDimension/SubdivisionStarGraph.lean#L39) identifies the generated check graph with the carrier blow-up. [`FractionalDimension.SameFamilyMain.native_ball_diameter_constants`](src/FractionalDimension/SameFamilyMain.lean#L164) gives the resulting native ball and diameter estimates. |

## Capacity bounds and related Lean lemmas

| Manuscript claim | Lean declaration and scope |
| --- | --- |
| Theorem 1.1(1), `thm:capacity`, and `lem:capacity-no-gate` | [`FractionalDimension.CapacityNoGate.capacity_no_gate`](capacity-no-gate/src/IntrinsicCapacity/CapacityNoGate.lean) proves this bound with a uniform componentwise cover and upper ball-volume growth. The historical [`FractionalDimension.LocalizedBound.localized_parameter_tradeoff`](src/FractionalDimension/LocalizedTradeoff.lean#L8) is the related local bound under connectedness, lower and upper ball estimates, upper sphere estimates, and a distance-scale condition. [`GenericStabilizer.PhysicalPauliSubgroup.ambient_localized_parameter_bound`](src/GenericStabilizer/ActualAmbientGeneratorsV1.lean#L76) applies that local estimate to actual signed physical generators. |
| Theorem 1.1(2), the no-gate case $h=2$, and `lem:separator` | [`FractionalDimension.CapacityNoGate.capacity_no_gate`](capacity-no-gate/src/IntrinsicCapacity/CapacityNoGate.lean) also gives $d^{\beta/(\beta-1)}\le K_{\mathrm{II}}n$. The cover exponent can differ from $\beta$ and the graphs can be disconnected. The proof uses the existing hereditary separator recursion in [`FractionalDimension.bgklDistanceInput_proved`](src/FractionalDimension/BGKLDistance.lean). |
| Pauli correctability, cleaning, and separated union, `const:lem:pauli-correctability`, `const:lem:cleaning`, `const:lem:separated-union` | [`FractionalDimension.BinaryStabilizer.correctable_iff_no_logical` and `clean_supported_complement`](src/FractionalDimension/Correctability.lean), and [`FractionalDimension.GeneratingPresentation.correctable_union_of_separated`](src/FractionalDimension/Correctability.lean#L341) give the corresponding binary Pauli statements. The logical-unitary hierarchy argument needs additional operators and commutator lemmas. |
| Proposition 6.11, `sat:prop:minimum-dimension`, for a general family | [`FractionalDimension.minimumIntrinsicDimension_eq_and_attained_without_external_inputs`](src/FractionalDimension/CompletedExternalInputs.lean#L19) uses $\beta>2$, a uniform cover at $\beta$, and a distance lower bound at scale $n^{1-1/\beta}$ in its construction inputs. This route applies to the Lean family above. The general manuscript proposition starts from the rate–distance saturation relation and $d\to\infty$. |
| Theorem 1.3, `fto:thm:stability`, correctable-ball ingredient | [`FractionalDimension.LocalizedBound.correctable_ball_of_sphere_power_bound`](src/FractionalDimension/LocalizedBalls.lean#L85), the native sphere bound, and the ordinary distance scale give the $cL$ correctable-ball argument for the constructed $h=2,\ \beta>2$ family. The full theorem also requires the actual Hamiltonian's local generation and the perturbation-band analysis. |

## Claims outside this Lean correspondence

- Theorem 1.2(1) at $\beta=2$ and the toric endpoint: the same-family
  declarations have a strict $\beta>2$ premise.
- Theorem 1.1(2) for $h\ge3$, Appendix C's hierarchy bounds
  (`app:prop:polynomial-logical-bound`, `app:cor:admissible-order`), and Theorem
  1.2(2): the higher-order logical action, arithmetic and toric constructions,
  and memory-completed simultaneous saturation are outside the checked
  declaration set.
- Theorem 1.3's isolated perturbation band and Theorem B.1
  (`thm:energy-barrier`): the correctability and carrier statements supply
  ingredients for the paper, with no corresponding band or barrier endpoint
  in the reviewed source.
- Appendix D (`app:linear-addressability`, `lin:thm:register`) and its
  D01–D05 interface (`contract:appendix-d-interface`): these arguments and
  proof obligations are outside the formalization. The manuscript gives
  the single-selector construction separately in Appendix A
  (`gen:lem:single-seed`).

## Evidence

The checked Lean sources use Lean 4.35.0 and the source manifest
`cb9403a0e0d062ac8e379b9dcba48c57e66b20ca0b44602986a96fa73f966f1e`.
The [recorded build and proof-check campaign](verification/native435/ORIGIN_CAMPAIGN_SUMMARY.json)
is bound to that manifest. This index compares the original proof collection with the manuscript at source level. The new [no-gate capacity proof](capacity-no-gate/README.md) has its own replay entry for compilation, a disconnected-code call, and a recursive axiom check. The map awaits author review for this manuscript version.
