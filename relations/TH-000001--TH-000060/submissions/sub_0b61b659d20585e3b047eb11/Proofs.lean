/-
  Assembled relation result for the BO ↔ ERI-symmetry study.

  `ChemRelation.Result` bundles every proved statement of the study.  Each field is
  relative to the candidate space `CS` of `report.json`, to the carrier convention
  `ChemRelation.bp1_carrier` (BP-1) and to the bridge premises recorded there;
  the identification bridge BP-2 is *excluded*, the bridges BP-3/BP-4a/BP-4b are kept
  as explicit hypotheses of the composition field, and BP-5 is a definition.

  本文件把 `Statements.lean` 中的逐条定理组装成主声明 `ChemRelation.Result`。
-/
import Definitions
import Statements

namespace ChemRelation

open MeasureTheory

/-- The full relation content of this study.

Left theory TH-000001 supplies the single-surface domain predicate `BO.SingleSurface`, the
definitional gap `BO.gap` (with the repulsion-cancelling identity `BO.gap_eq` and the
crossing exclusion `BO.crossing_excludes`).  Right theory TH-000060 supplies the real-orbital
two-electron integral `ERISYM.eri`, its exchange symmetry `ERISYM.exchangePairs`, the eightfold
variant list with `ERISYM.valueOnVariants` / `ERISYM.variantCount_le`, and a nontrivial concrete
instance `ERISYM.distinctIntegralWitness`.

What is proved: the two interfaces have **opposite swap character** on their energy-valued
two-slot objects — the left gap is odd, the right integral is even — so the identification
bridge BP-2 collapses to zero and is refuted, and imposing it would empty the left's
single-surface domain.  What survives is a *conditional composition*: an ERI-built surface
(BP-3) is invariant under the eightfold relabelling orbits, and with orbit-invariant coupling
magnitudes and relevance selection (BP-4a/BP-4b) that makes those orbits symmetries of the
left's domain; the admissible form of the bridge is a *difference* of diagonal Coulomb
integrals, not an equality with one. -/
structure Claim : Prop where
  /-- **S1.**  A two-slot functional that is both even and odd under the same slot exchange
  vanishes identically. -/
  dichotomy : ∀ {α : Type*} (F : α → α → ℝ),
    (∀ a b, F a b = F b a) → (∀ a b, F a b = - F b a) → ∀ a b, F a b = 0
  /-- **S2.**  The left adiabatic gap is odd under exchange of the two state labels. -/
  gapOdd : ∀ {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (n m : S),
    (BO.gap M R n m).val = -(BO.gap M R m n).val
  /-- **S3.**  The left gap vanishes on the diagonal. -/
  gapDiagonal : ∀ {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (n : S),
    (BO.gap M R n n).val = 0
  /-- **S4.**  Same pair of labels, opposite parity: the left gap flips sign, the right
  integral does not. -/
  parity : ∀ {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (n m : ι × ι),
    (BO.gap M R n m).val = -(BO.gap M R m n).val ∧
      ERISYM.eri μ χ (n, m) = ERISYM.eri μ χ (m, n)
  /-- **S5.**  The identification bridge BP-2 forces every two-electron integral to vanish. -/
  identificationZero : ∀ {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (h : GapEqualsERI M μ χ R),
    ∀ q : ERISYM.Quartet ι, ERISYM.eri μ χ q = 0
  /-- **S6 (main).**  BP-2 is refuted by any nontrivial ERI data. -/
  noIdentification : ∀ {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (hnz : ∃ q : ERISYM.Quartet ι, ERISYM.eri μ χ q ≠ 0),
    ¬ GapEqualsERI M μ χ R
  /-- **S7.**  Under BP-2 the left's single-surface domain is empty. -/
  domainEmptied : ∀ {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (h : GapEqualsERI M μ χ R) {n m : ι × ι}
    (hr : M.relevant R n m) (hne : m ≠ n) (ε tol : ℝ),
    ¬ BO.SingleSurface M n ε tol
  /-- **S8.**  A surface-preserving relabelling preserves the value of every gap. -/
  gapMap : ∀ {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (σ : S → S),
    (∀ n : S, BO.surface M R (σ n) = BO.surface M R n) → ∀ n m : S,
    (BO.gap M R (σ n) (σ m)).val = (BO.gap M R n m).val
  /-- **S9.**  The same relabelling preserves the nonadiabaticity `η` when the coupling
  magnitudes are invariant. -/
  etaMap : ∀ {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (σ : S → S),
    (∀ n : S, BO.surface M R (σ n) = BO.surface M R n) →
    (∀ n m : S,
      (M.couplingMagnitude R (σ n) (σ m)).val = (M.couplingMagnitude R n m).val) →
    ∀ n m : S, BO.eta M R (σ n) (σ m) = BO.eta M R n m
  /-- **S10.**  Such a relabelling is a symmetry of the single-surface domain predicate. -/
  domainInvariant : ∀ {Geom S : Type*} (M : BO.Model Geom S) (σ : Equiv.Perm S),
    (∀ (R : Geom) (n : S), BO.surface M R (σ n) = BO.surface M R n) →
    (∀ (R : Geom) (n m : S),
      (M.couplingMagnitude R (σ n) (σ m)).val = (M.couplingMagnitude R n m).val) →
    (∀ (R : Geom) (n m : S), M.relevant R (σ n) (σ m) ↔ M.relevant R n m) →
    ∀ (n : S) (ε tol : ℝ), BO.SingleSurface M (σ n) ε tol ↔ BO.SingleSurface M n ε tol
  /-- **S11.**  An ERI-built surface is invariant under the eightfold label action. -/
  surfaceOfERI : ∀ {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ERISYM.Quartet ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ)
    (Φ : Geom → ℝ → ℝ), SurfaceFromERI M μ χ Φ →
    (∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ)) →
    ∀ {G : Type*} [Group G] [MulAction G (ERISYM.Quartet ι)],
    (∀ (g : G) (q : ERISYM.Quartet ι), g • q ∈ ERISYM.variants q) →
    ∀ (g : G) (R : Geom) (q : ERISYM.Quartet ι), BO.surface M R (g • q) = BO.surface M R q
  /-- **S12 (conditional composition).**  ERI-built energetics plus orbit-invariant coupling
  and relevance make the ERI relabelling group a symmetry of the left's domain. -/
  composition : ∀ {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ERISYM.Quartet ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ)
    (Φ : Geom → ℝ → ℝ), SurfaceFromERI M μ χ Φ →
    (∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ)) →
    ∀ {G : Type*} [Group G] [MulAction G (ERISYM.Quartet ι)],
    (∀ (g : G) (q : ERISYM.Quartet ι), g • q ∈ ERISYM.variants q) →
    (∀ (g : G) (R : Geom) (n m : ERISYM.Quartet ι),
      (M.couplingMagnitude R (g • n) (g • m)).val = (M.couplingMagnitude R n m).val) →
    (∀ (g : G) (R : Geom) (n m : ERISYM.Quartet ι),
      M.relevant R (g • n) (g • m) ↔ M.relevant R n m) →
    ∀ (g : G) (q : ERISYM.Quartet ι) (ε tol : ℝ),
      BO.SingleSurface M (g • q) ε tol ↔ BO.SingleSurface M q ε tol
  /-- **S13.**  The concrete ERI-built model satisfies the admissible bridge BP-5. -/
  admissibleModel : ∀ {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ), EnergyIsDiagonalERI (eriModel μ χ) μ χ
  /-- **S14.**  The admissible bridge makes the gap a difference of diagonal integrals. -/
  admissibleGap : ∀ {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) (a b : ι × ι),
    (BO.gap (eriModel μ χ) () a b).val
      = ERISYM.eri μ χ (b, b) - ERISYM.eri μ χ (a, a)
  /-- **S16 (sharpness).**  BP-2 holds whenever the ERI data is trivial. -/
  trivialCase : ∀ {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) (R : Geom),
    (∀ q : ERISYM.Quartet ι, ERISYM.eri μ χ q = 0) → GapEqualsERI (zeroModel Geom (ι × ι)) μ χ R
  /-- **S15.**  Concrete non-vacuity witness: both sides nontrivial and simultaneously
  satisfiable. -/
  witness : ∃ (M : BO.Model Unit (Bool × Bool)) (μ : Measure ℝ) (χ : Bool → ℝ → ℝ),
      (∀ q : ERISYM.Quartet Bool,
        Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ)) ∧
      (∃ a b : Bool × Bool, (BO.gap M () a b).val ≠ 0) ∧
      (∃ q : ERISYM.Quartet Bool, ERISYM.eri μ χ q ≠ 0) ∧
      BO.SingleSurface M (false, false) 1 1 ∧
      ERISYM.Eightfold (ERISYM.eri μ χ) (false, false) (true, true)

/-- **Main declaration `ChemRelation.Result`.** -/
theorem Result : Claim where
  dichotomy := swapCharacter_collapse
  gapOdd := gap_antisymm
  gapDiagonal := gap_self
  parity := parity_dichotomy
  identificationZero := eri_eq_zero_of_identification
  noIdentification := no_identification
  domainEmptied := identification_empties_domain
  gapMap := gap_map
  etaMap := eta_map
  domainInvariant := domain_invariant
  surfaceOfERI := surface_map_of_eri
  composition := domain_invariant_of_eri
  admissibleModel := eriModel_isDiagonal
  admissibleGap := eriModel_gap
  trivialCase := identification_trivial_case
  witness := nonvacuous_witness

end ChemRelation
