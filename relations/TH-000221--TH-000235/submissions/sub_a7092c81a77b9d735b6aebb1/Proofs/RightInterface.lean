/-
  Interface copy of accepted right formalization.
  theory_no: TH-000235
  version: 1
  submission_id: sub_2f3728b295605a08e7cd4979
  repo_path: theories/TH-000235/v1/submissions/sub_2f3728b295605a08e7cd4979
  repo_commit: 5fab6c8ff67ba768a96e150cb63805a4e53b70c0

  Declaration names, signatures and proof terms are kept verbatim from the
  accepted `Definitions.lean`, `Statements.lean` and `Proofs/Witness.lean`.
  Module-local imports are removed so the copy is self-contained as
  `Proofs.RightInterface`; all original section and namespace boundaries,
  including those in `Statements.lean`, are retained unchanged.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- ===== Verbatim source body from `right_source/Definitions.lean` (module-local imports removed) ===== -/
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

/- ===== Verbatim source body from `right_source/Statements.lean` (module-local imports removed) ===== -/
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

/- ===== Verbatim source body from `right_source/Proofs/Witness.lean` (module-local imports removed) ===== -/
/-
Concrete witnesses and non-vacuity checks for TH-000235.

The positive-gap witness uses `Q = ℝ`, `D = [0, 1]`, `a = 1`, `b = 1`,
`d = 0`.  Its gap is constantly `sqrt 5`, so it admits the explicit uniform
lower bound `ε = 1` and its seam is empty.  The accessible witness uses
`a(q) = q`, `b(q) = q`, `d(q) = 0`, whose seam is `{0}` and whose gap vanishes
at `0`; on the compact domain `[-1, 1]` it has no strictly positive uniform
lower bound.  Together the two witnesses show that both branches of the
dichotomy occur and that the disjointness hypothesis is essential for the
positive-gap conclusion.
-/

set_option linter.unusedVariables false

namespace CISEAM

noncomputable section

/-! ## Positive-gap witness -/

/-- First diagonal coefficient of the positive-gap witness. -/
def witnessA : ℝ → ℝ := fun _ => 1

/-- Off-diagonal coefficient of the positive-gap witness. -/
def witnessB : ℝ → ℝ := fun _ => 1

/-- Second diagonal coefficient of the positive-gap witness. -/
def witnessD : ℝ → ℝ := fun _ => 0

/-- The compact confined domain `[0, 1]` of the positive-gap witness. -/
def witnessDomain : Set ℝ := Set.Icc (0 : ℝ) 1

/-- The positive-gap witness has an empty CI seam. -/
theorem witness_seam_eq_empty :
    seam witnessA witnessB witnessD = ∅ := by
  ext q
  simp [seam, witnessA, witnessB, witnessD]

/-- The gap of the positive-gap witness is the constant `sqrt 5`. -/
theorem witness_gap (q : ℝ) :
    gap witnessA witnessB witnessD q = Real.sqrt 5 := by
  simp [gap, witnessA, witnessB, witnessD]
  norm_num

/-- The positive-gap witness admits the explicit lower bound `1`. -/
theorem witness_gap_ge_one (q : ℝ) :
    1 ≤ gap witnessA witnessB witnessD q := by
  rw [witness_gap]
  rw [Real.le_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 5 by norm_num)]
  norm_num

/-- The positive-gap witness has pointwise strictly positive gap. -/
theorem witness_gap_pos (q : ℝ) :
    0 < gap witnessA witnessB witnessD q := by
  have h := witness_gap_ge_one q
  linarith

/-- The compact domain `[0, 1]` of the positive-gap witness is compact. -/
theorem witnessDomain_isCompact : IsCompact witnessDomain := by
  simpa [witnessDomain] using
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))

/-- Non-vacuity check: the hypotheses of the main positive-gap theorem are
realized by a concrete model. -/
theorem witness_main_theorem_instance :
    ∃ ε > 0, ∀ q ∈ witnessDomain, ε ≤ gap witnessA witnessB witnessD q := by
  refine exists_pos_gap_of_seam_disjoint (a := witnessA) (b := witnessB)
    (d := witnessD) continuous_const continuous_const continuous_const
    witnessDomain_isCompact ?_
  rw [witness_seam_eq_empty]
  exact Set.inter_empty witnessDomain

/-- The explicit positive lower bound `ε = 1` for the witness. -/
theorem witness_explicit_epsilon :
    ∃ ε > 0, ∀ q ∈ witnessDomain, ε ≤ gap witnessA witnessB witnessD q :=
  ⟨1, by norm_num, fun q _ => witness_gap_ge_one q⟩

/-- Concrete instantiation of the seam-exclusion/positive-gap equivalence. -/
theorem witness_disjoint_iff_gap_pos_instance :
    witnessDomain ∩ seam witnessA witnessB witnessD = ∅ ↔
      ∀ q ∈ witnessDomain, 0 < gap witnessA witnessB witnessD q := by
  constructor
  · intro _ q _
    exact witness_gap_pos q
  · intro _
    rw [witness_seam_eq_empty]
    exact Set.inter_empty witnessDomain

/-- Concrete instantiation of the seam-accessibility dichotomy on the
positive-gap witness. -/
theorem witness_dichotomy_instance :
    (∃ ε > 0, ∀ q ∈ witnessDomain,
      ε ≤ gap witnessA witnessB witnessD q) ∨
      (∃ q ∈ witnessDomain, gap witnessA witnessB witnessD q = 0) := by
  refine seam_accessibility_dichotomy witnessA witnessB witnessD
    continuous_const continuous_const continuous_const witnessDomain_isCompact

/-- No continuous path inside the witness domain reaches its (empty) seam. -/
theorem witness_no_path_instance (γ : ConfinedPath witnessDomain) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ seam witnessA witnessB witnessD := by
  refine no_path_reaches_seam witnessA witnessB witnessD ?_ γ
  rw [witness_seam_eq_empty]
  exact Set.inter_empty witnessDomain

/-! ## Accessible zero-gap witness -/

/-- First diagonal coefficient of the crossing witness, `a(q) = q`. -/
def witnessCrossA : ℝ → ℝ := fun q => q

/-- Off-diagonal coefficient of the crossing witness, `b(q) = q`. -/
def witnessCrossB : ℝ → ℝ := fun q => q

/-- Second diagonal coefficient of the crossing witness, `d(q) = 0`. -/
def witnessCrossD : ℝ → ℝ := fun _ => 0

/-- The confined domain `{0}` of the crossing witness. -/
def witnessCrossDomain : Set ℝ := {0}

/-- The seam of the crossing witness is the singleton `{0}`. -/
theorem witnessCross_seam_eq_singleton :
    seam witnessCrossA witnessCrossB witnessCrossD = {0} := by
  ext q
  simp [seam, witnessCrossA, witnessCrossB, witnessCrossD]

/-- The gap of the crossing witness vanishes at the origin. -/
theorem witnessCross_gap_zero :
    gap witnessCrossA witnessCrossB witnessCrossD 0 = 0 := by
  simp [gap, witnessCrossA, witnessCrossB, witnessCrossD]

/-- The crossing-witness gap is `sqrt (5 q²)`. -/
theorem witnessCross_gap (q : ℝ) :
    gap witnessCrossA witnessCrossB witnessCrossD q = Real.sqrt (5 * q ^ 2) := by
  simp only [gap, witnessCrossA, witnessCrossB, witnessCrossD, sub_zero]
  congr 1
  ring

/-- The zero set of the crossing-witness gap is the singleton `{0}`. -/
theorem witnessCross_zeroSet_eq_singleton :
    {q : ℝ | gap witnessCrossA witnessCrossB witnessCrossD q = 0} = {0} := by
  ext q
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [witnessCross_gap] at h
    have hle : 5 * q ^ 2 ≤ 0 :=
      (Real.sqrt_eq_zero' (x := 5 * q ^ 2)).mp h
    have hq2 : q ^ 2 = 0 := by nlinarith [sq_nonneg q]
    exact sq_eq_zero_iff.mp hq2
  · intro h
    subst q
    simp [witnessCross_gap]

/-- Concrete instantiation of the seam-equals-zero-set characterization on the
crossing witness: both sides are the singleton `{0}`. -/
theorem witnessCross_seam_eq_zeroSet_instance :
    seam witnessCrossA witnessCrossB witnessCrossD =
      {q : ℝ | gap witnessCrossA witnessCrossB witnessCrossD q = 0} := by
  rw [witnessCross_seam_eq_singleton, witnessCross_zeroSet_eq_singleton]

/-- The origin belongs to the seam of the crossing witness. -/
theorem witnessCross_mem_seam :
    (0 : ℝ) ∈ seam witnessCrossA witnessCrossB witnessCrossD := by
  rw [witnessCross_seam_eq_singleton]
  exact Set.mem_singleton 0

/-- The crossing-witness domain meets its seam. -/
theorem witnessCross_inter_nonempty :
    (witnessCrossDomain ∩
      seam witnessCrossA witnessCrossB witnessCrossD).Nonempty := by
  refine ⟨0, ?_, witnessCross_mem_seam⟩
  simp [witnessCrossDomain]

/-- Non-vacuity check: the main accessibility theorem applies to a concrete
crossing model. -/
theorem witness_zero_gap_accessible :
    ∃ q ∈ witnessCrossDomain,
      gap witnessCrossA witnessCrossB witnessCrossD q = 0 := by
  exact exists_zero_gap_of_inter_nonempty witnessCrossA witnessCrossB
    witnessCrossD witnessCross_inter_nonempty

/-- The `{0}` domain of the crossing witness is compact. -/
theorem witnessCrossDomain_isCompact : IsCompact witnessCrossDomain := by
  exact (isCompact_singleton : IsCompact ({0} : Set ℝ))

/-- Concrete instantiation of the seam-accessibility dichotomy on the
crossing witness. -/
theorem witnessCross_dichotomy_instance :
    (∃ ε > 0, ∀ q ∈ witnessCrossDomain,
      ε ≤ gap witnessCrossA witnessCrossB witnessCrossD q) ∨
      (∃ q ∈ witnessCrossDomain,
        gap witnessCrossA witnessCrossB witnessCrossD q = 0) := by
  refine seam_accessibility_dichotomy witnessCrossA witnessCrossB witnessCrossD
    continuous_id continuous_id continuous_const witnessCrossDomain_isCompact

/-- Sharpness check: on the compact interval `[-1, 1]` the crossing witness
has no strictly positive uniform gap, because its gap vanishes at `0` while
`0 ∈ [-1, 1]`. -/
theorem witnessCross_no_pos_gap_on_Icc :
    ¬ ∃ ε > 0, ∀ q ∈ Set.Icc (-1 : ℝ) 1,
      ε ≤ gap witnessCrossA witnessCrossB witnessCrossD q := by
  rintro ⟨ε, hε, hle⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> norm_num
  have h0 := hle 0 h0mem
  rw [witnessCross_gap_zero] at h0
  linarith

end

end CISEAM
