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
import Statements
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
