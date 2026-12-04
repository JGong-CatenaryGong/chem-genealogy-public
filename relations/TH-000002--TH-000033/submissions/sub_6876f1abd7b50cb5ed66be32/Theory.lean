/-
  ChemRelation — entry module for the relation probe between
  TH-000002 Conical Intersection (锥形交叉, namespace `CI`) and
  TH-000033 Kasha–Vavilov Rule (Kasha–Vavilov 规则, namespace
  `KashaVavilov`).

  Verdict: `mathematicalCoincidence` (proved) for the formal mixing-factor
  identity, with the stronger `resultEquivalence` reading refuted inside the
  declared candidate space.

  What is proved / 已证明内容:
  * **Range obstruction.**  Under `KashaVavilov.RateData` the Kasha upper-level
    yield and total fluorescence yield lie in $[0,1]$, while `CI.gap` is
    unbounded above.  Hence no arbitrary parameter-dependent bridge (rate
    tables and level index satisfying `RateData`) can make the CI gap a nonzero
    multiple of either yield at every CI triple:
    `ChemRelation.no_kasha_upper_bridge`,
    `ChemRelation.no_kasha_fluo_bridge`.  This refutes the natural
    scale-proportional `resultEquivalence` reading.
  * **Mixing-factor coincidence.**  Under the explicit formal bridge
    $(\mathrm{rad}_1,\mathrm{ic}_1)=(\kappa\,4b^2,\kappa\,(a-d)^2)$ with
    $\kappa\ne0$, the Kasha upper-level yield at `N = 1` equals the CI mixing
    factor $4b^2/\mathrm{gap}^2$:
    `ChemRelation.mixingUpper_eq_mixingFactor`.  Its zero locus is exactly the
    CI coupling-zero locus (`ChemRelation.mixingUpper_eq_zero_iff`), so CI
    degeneracy implies the Kasha rule
    (`ChemRelation.ci_degenerate_implies_kasha`) but not conversely
    (`ChemRelation.kasha_not_implies_ci_degenerate`).
  * **Nonempty witnesses.**  `ChemRelation.left_degenerate_witness`,
    `ChemRelation.left_nonzero_witness`, `ChemRelation.kashaZero_rule`,
    `ChemRelation.kashaOne_upper`, `ChemRelation.witness_pair`.

  What is not claimed / 未声明内容:
  * No chemical or physical bridge between the two cards.  The mixing-factor
    bridge identifies *squared energy matrix elements* with *rates* through an
    arbitrary positive constant $\kappa$ with units s⁻¹·energy⁻²; neither
    Theory Card declares such a correspondence.  The identity is therefore a
    mathematical coincidence in the sense of the platform glossary: the same
    dimensionless form appears in both interfaces while the quantities mean
    unrelated things in their own domains.
  * No claim that the theories are unrelated.  Arbitrary-function zero-locus
    bridges (choose `rad 1` pointwise to track `CI.gap = 0`) are excluded from
    the candidate space as unfalsifiable, not proved impossible.
  * No coverage of pump depletion, nonadiabatic dynamics, molecular electronic
    structure or time-dependent kinetics; both cards' applicability boundaries
    are inherited.

  Module layout / 模块布局:
  * `Proofs/LeftInterface.lean` — source-annotated verbatim CI interface copy
    (TH-000002 v3, original submission
    `sub_c0fddfebb75a0cfd6ee10afa`, repo commit
    `24bdc23c5843e25471f55c22db382205fe2d9aa5`);
  * `Proofs/RightInterface.lean` — source-annotated verbatim KashaVavilov
    interface copy (TH-000033 v3, original submission
    `sub_898aeef261bd6266d3eab5ae`, repo commit
    `bf5b0d5ad0f8d6167e269ecb8e6f9faf7326f2c9`);
  * `Definitions.lean` — `mixingRad`, `mixingIc`, `mixingUpper`,
    `KashaBridge`, `KashaUpperPremise`, `KashaFluoPremise`, `BoundedBridge`;
  * `Proofs.lean` — range bounds, unboundedness, the two no-go theorems, the
    mixing-factor identity and witnesses;
  * `Statements.lean` — `ChemRelation.ResultStatement` and the primary
    declaration `ChemRelation.Result`;
  * `Theory.lean` — this root module.

  Kernel compatibility: both endpoints are on kernel-1.0.0
  (leanprover/lean4:v4.36.0, mathlib v4.36.0).  The left interface imports
  `ChemLean.Kernel.Spectral`; the right interface imports no kernel module but
  is compiled against the same release, so `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

noncomputable section

namespace ChemRelation

/-- Entry-point re-export of the primary declaration. -/
theorem TheoryResult : ResultStatement := Result

end ChemRelation
