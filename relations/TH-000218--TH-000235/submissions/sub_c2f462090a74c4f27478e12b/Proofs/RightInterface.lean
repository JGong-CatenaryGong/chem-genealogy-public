import ChemLean.Kernel.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Interface copy of right theory TH-000235 (version 1, submission sub_2f3728b295605a08e7cd4979).
Declarations and signatures are unchanged.
-/
/-
Definitions for TH-000235:
Conical-Intersection Seam Accessibility in a Compact Confined Domain.

The nuclear-coordinate space `Q` is an arbitrary topological space, because the
two properties actually used by the card---continuity of the coefficient
functions and compactness of the confined domain `D`---are purely topological.
No metric, manifold, or finite-dimensional structure is assumed.

For continuous real coefficient functions `a`, `b`, and `d` the two-level
Hamiltonian is `H(q) = [[a q, b q], [b q, d q]]`, its adiabatic gap is
`ΔE(q) = sqrt((a q - d q)^2 + 4 (b q)^2)`, and the conical-intersection seam is
`C = {q | a q = d q ∧ b q = 0}`.  These definitions are local to this artifact;
the convention records reuse `ChemLean.Kernel.Units.QuantityConvention`.
-/

namespace CISEAM

open ChemLean.Kernel

noncomputable section

/-- Convention record for the nuclear-coordinate space `Q`. -/
def nuclearCoordinateConvention : QuantityConvention :=
  { symbol := "Q"
    unit := "unspecified coordinate unit (abstract topological domain)"
    reference := "static nuclear-coordinate space carrying the compact confined domain D" }

/-- Convention record for the adiabatic gap `ΔE`. -/
def adiabaticGapConvention : QuantityConvention :=
  { symbol := "ΔE"
    unit := "energy unit (Joule in coherent SI)"
    reference := "adiabatic gap of the real symmetric two-level Hamiltonian H(q)" }

variable {Q : Type*} [TopologicalSpace Q]

/-- The real symmetric two-level Hamiltonian
`H(q) = [[a q, b q], [b q, d q]]`. -/
def hamiltonian (a b d : Q → ℝ) (q : Q) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a q, b q; b q, d q]

/-- The adiabatic gap
`ΔE(q) = sqrt((a q - d q)^2 + 4 (b q)^2)`. -/
def gap (a b d : Q → ℝ) (q : Q) : ℝ :=
  Real.sqrt ((a q - d q) ^ 2 + 4 * (b q) ^ 2)

/-- The two-level conical-intersection seam
`C = {q | a q = d q ∧ b q = 0}`. -/
def seam (a b d : Q → ℝ) : Set Q :=
  {q | a q = d q ∧ b q = 0}

/-- A continuous path whose closed parameter interval `[0, 1]` is mapped into
the confined domain `D`.  The image outside `[0, 1]` is irrelevant. -/
structure ConfinedPath (D : Set Q) where
  toFun : ℝ → Q
  continuous_toFun : Continuous toFun
  mem_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, toFun t ∈ D

end

end CISEAM

/-
Statements and proofs for TH-000235:
Conical-Intersection Seam Accessibility in a Compact Confined Domain.

The artifact proves, for continuous real coefficient functions `a, b, d` on a
topological nuclear-coordinate space `Q`:

* the CI seam `C = {q | a q = d q ∧ b q = 0}` is exactly the zero set of the
  adiabatic gap `ΔE`;
* `D ∩ C = ∅` is equivalent to pointwise strict positivity of `ΔE` on `D`;
* if `D` is compact and `D ∩ C = ∅`, then `ΔE` has a strictly positive uniform
  lower bound on `D`;
* no continuous path contained in `D` reaches `C` when `D ∩ C = ∅`;
* if `D ∩ C ≠ ∅`, a zero-gap point inside `D` is accessible;
* for every compact `D`, exactly one of the two alternatives (uniform positive
  gap or accessible zero-gap point) holds in the sense of a dichotomy.

The static statement does not mention nonadiabatic couplings, trajectory flux,
nonradiative rates, or the effect of aggregation on `D`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CISEAM

noncomputable section

variable {Q : Type*} [TopologicalSpace Q]

/-! ## The CI seam is exactly the zero set of the adiabatic gap -/

/-- The two-level CI seam `C = {q | a q = d q ∧ b q = 0}` is exactly the set of
points where the adiabatic gap `ΔE(q) = sqrt((a q - d q)^2 + 4 (b q)^2)`
vanishes. -/
theorem seam_eq_zeroSet (a b d : Q → ℝ) :
    seam a b d = {q : Q | gap a b d q = 0} := by
  ext q
  constructor
  · rintro ⟨had, hb⟩
    simp [gap, had, hb]
  · intro hq
    have hq' : Real.sqrt ((a q - d q) ^ 2 + 4 * (b q) ^ 2) = 0 := by
      simpa [gap] using hq
    have hle : (a q - d q) ^ 2 + 4 * (b q) ^ 2 ≤ 0 :=
      (Real.sqrt_eq_zero' (x := (a q - d q) ^ 2 + 4 * (b q) ^ 2)).mp hq'
    have hnonneg : 0 ≤ (a q - d q) ^ 2 + 4 * (b q) ^ 2 := by
      have h1 : 0 ≤ (a q - d q) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 4 * (b q) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      exact add_nonneg h1 h2
    have hsum : (a q - d q) ^ 2 + 4 * (b q) ^ 2 = 0 := le_antisymm hle hnonneg
    have hb2 : (b q) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a q - d q), sq_nonneg (b q)]
    have had2 : (a q - d q) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a q - d q), sq_nonneg (b q)]
    constructor
    · have hsub : a q - d q = 0 := sq_eq_zero_iff.mp had2
      linarith
    · exact sq_eq_zero_iff.mp hb2

/-! ## Continuity and strict positivity -/

/-- Continuity of the adiabatic gap follows from continuity of `a`, `b`, and
`d`. -/
theorem continuous_gap (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hd : Continuous d) : Continuous (gap a b d) := by
  have h1 : Continuous (fun q : Q => (a q - d q) ^ 2) := (ha.sub hd).pow 2
  have h2 : Continuous (fun q : Q => 4 * (b q) ^ 2) :=
    continuous_const.mul (hb.pow 2)
  have h3 : Continuous (fun q : Q => (a q - d q) ^ 2 + 4 * (b q) ^ 2) :=
    h1.add h2
  exact Real.continuous_sqrt.comp h3

/-- A point of `D` cannot lie in the seam when the two sets are disjoint. -/
theorem not_mem_seam_of_disjoint (a b d : Q → ℝ) {D : Set Q}
    (hdisj : D ∩ seam a b d = ∅) {q : Q} (hq : q ∈ D) : q ∉ seam a b d := by
  intro hqC
  have hmem : q ∈ D ∩ seam a b d := ⟨hq, hqC⟩
  rw [hdisj] at hmem
  exact (Set.notMem_empty q) hmem

/-- Pointwise strict positivity of the gap on `D` from complete seam
exclusion. -/
theorem gap_pos_of_seam_disjoint (a b d : Q → ℝ) {D : Set Q}
    (hdisj : D ∩ seam a b d = ∅) : ∀ q ∈ D, 0 < gap a b d q := by
  intro q hq
  have hqC : q ∉ seam a b d := not_mem_seam_of_disjoint a b d hdisj hq
  have hne : gap a b d q ≠ 0 := by
    intro h0
    apply hqC
    have hmem : q ∈ {q : Q | gap a b d q = 0} := h0
    rwa [← seam_eq_zeroSet a b d] at hmem
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)

/-- Complete seam exclusion is equivalent to pointwise strict positivity of the
adiabatic gap on the confined domain. -/
theorem seam_disjoint_iff_gap_pos (a b d : Q → ℝ) (D : Set Q) :
    D ∩ seam a b d = ∅ ↔ ∀ q ∈ D, 0 < gap a b d q := by
  constructor
  · intro hdisj
    exact gap_pos_of_seam_disjoint a b d hdisj
  · intro hpos
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    have hgap : gap a b d q = 0 := by
      have hmem : q ∈ {q : Q | gap a b d q = 0} := by
        rw [← seam_eq_zeroSet a b d]
        exact hq.2
      exact hmem
    have hqt : 0 < gap a b d q := hpos q hq.1
    linarith

/-! ## Compactness gives a uniform strictly positive gap -/

/-- If the confined domain `D` is compact and avoids the CI seam, then
continuity of the adiabatic gap yields a strictly positive uniform lower
bound `ε` on `D`. -/
theorem exists_pos_gap_of_seam_disjoint
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    {D : Set Q} (hcompact : IsCompact D) (hdisj : D ∩ seam a b d = ∅) :
    ∃ ε > 0, ∀ q ∈ D, ε ≤ gap a b d q := by
  have hcont : Continuous (gap a b d) := continuous_gap a b d ha hb hd
  have hpos : ∀ q ∈ D, 0 < gap a b d q :=
    gap_pos_of_seam_disjoint a b d hdisj
  exact hcompact.exists_forall_le' (f := gap a b d) hcont.continuousOn hpos

/-! ## Paths inside the confined domain -/

/-- No continuous path contained in `D` can reach the CI seam when `D` and `C`
are disjoint. -/
theorem no_path_reaches_seam (a b d : Q → ℝ) {D : Set Q}
    (hdisj : D ∩ seam a b d = ∅) (γ : ConfinedPath D) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ seam a b d := by
  intro t ht hC
  exact not_mem_seam_of_disjoint a b d hdisj (γ.mem_Icc t ht) hC

/-! ## Accessibility of a zero-gap point -/

/-- If `D` meets the CI seam, then a zero-gap point inside `D` is accessible. -/
theorem exists_zero_gap_of_inter_nonempty (a b d : Q → ℝ) {D : Set Q}
    (h : (D ∩ seam a b d).Nonempty) :
    ∃ q ∈ D, gap a b d q = 0 := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨hqD, hqC⟩ := hq
  refine ⟨q, hqD, ?_⟩
  have hmem : q ∈ {q : Q | gap a b d q = 0} := by
    rw [← seam_eq_zeroSet a b d]
    exact hqC
  exact hmem

/-- For every compact confined domain `D`, either the seam is excluded with a
strictly positive uniform gap, or a zero-gap point is accessible inside
`D`. -/
theorem seam_accessibility_dichotomy
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    {D : Set Q} (hcompact : IsCompact D) :
    (∃ ε > 0, ∀ q ∈ D, ε ≤ gap a b d q) ∨ (∃ q ∈ D, gap a b d q = 0) := by
  by_cases h : D ∩ seam a b d = ∅
  · exact Or.inl (exists_pos_gap_of_seam_disjoint a b d ha hb hd hcompact h)
  · have hne : (D ∩ seam a b d).Nonempty := Set.nonempty_iff_ne_empty.mpr h
    exact Or.inr (exists_zero_gap_of_inter_nonempty a b d hne)

end

end CISEAM
