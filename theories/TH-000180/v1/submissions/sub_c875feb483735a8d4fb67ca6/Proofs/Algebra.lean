/-
# Algebraic layer

Elementary facts about the curvature `g''(x,T) = RT/(x(1-x)) - 2W`: its value at
the critical composition, its minimum over composition, the exact position of
the sign change in temperature, and the two spinodal compositions as roots of
`g'' = 0` below `T_c`.

These are pure real-algebra computations (plus `Real.sqrt` bookkeeping); the
analytic input is confined to `Proofs/Derivative.lean`.
-/
import Definitions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace ChemLean.REGSOL

noncomputable section

/-! ### The elementary bound `x (1 - x) ≤ 1/4` -/

theorem mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

theorem mul_one_sub_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < x * (1 - x) :=
  mul_pos hx.1 (by linarith [hx.2])

theorem two_R_ne_zero (M : Model) : (2 : ℝ) * M.constants.R ≠ 0 := by
  have h := M.constants.R_pos
  positivity

/-! ### Value at the critical composition -/

theorem curvature_half (M : Model) (T : ℝ) :
    curvature M T (1 / 2) = 4 * (M.constants.R * T) - 2 * M.W := by
  rw [curvature]
  have h : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  rw [h]
  field_simp

theorem criticalTemperature_pos (M : Model) (hW : 0 < M.W) : 0 < criticalTemperature M := by
  rw [criticalTemperature]
  exact div_pos hW (by have h := M.constants.R_pos; linarith)

/-- At `T = T_c` the curvature vanishes at the critical composition `1/2`. -/
theorem curvature_at_critical (M : Model) :
    curvature M (criticalTemperature M) (1 / 2) = 0 := by
  rw [curvature_half, criticalTemperature]
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  field_simp
  ring

/-- `4 R T - 2 W` is the minimum of the curvature over composition. -/
theorem curvature_ge_four_mul (M : Model) (T : ℝ) (hT : 0 ≤ T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    4 * (M.constants.R * T) - 2 * M.W ≤ curvature M T x := by
  have hprod := mul_one_sub_pos hx
  have hle := mul_one_sub_le_quarter x
  have hRT : 0 ≤ M.constants.R * T := mul_nonneg (le_of_lt M.constants.R_pos) hT
  have hkey : M.constants.R * T / (1 / 4) ≤ M.constants.R * T / (x * (1 - x)) :=
    div_le_div_of_nonneg_left hRT hprod hle
  have h4 : M.constants.R * T / (1 / 4) = 4 * (M.constants.R * T) := by
    field_simp
  rw [curvature, ← h4]
  linarith

theorem curvature_min_at_half (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : curvature M T (1 / 2) ≤ curvature M T x := by
  rw [curvature_half]
  exact curvature_ge_four_mul M T (le_of_lt hT) hx

/-- `1/2` is the *unique* minimiser of the curvature over composition. -/
theorem curvature_lt_at_half (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ 1 / 2) :
    curvature M T (1 / 2) < curvature M T x := by
  have hprod := mul_one_sub_pos hx
  have hRT : 0 < M.constants.R * T := mul_pos M.constants.R_pos hT
  have hne' : 2 * x - 1 ≠ 0 := by
    intro h
    apply hne
    linarith
  have hsq : 0 < (2 * x - 1) ^ 2 := by
    have h := sq_pos_of_ne_zero hne'
    simpa [pow_two] using h
  have h4 : 4 * (x * (1 - x)) < 1 := by nlinarith [hsq]
  have hlt : 4 < (x * (1 - x))⁻¹ := by
    rw [← one_div, lt_div_iff₀ hprod]
    exact h4
  have hmul := mul_lt_mul_of_pos_left hlt hRT
  have hcrit : curvature M T (1 / 2) = 4 * (M.constants.R * T) - 2 * M.W := curvature_half M T
  have hx' : curvature M T x = M.constants.R * T * (x * (1 - x))⁻¹ - 2 * M.W := by
    rw [curvature, div_eq_mul_inv]
  rw [hcrit, hx']
  linarith [hmul]

/-- The curvature at `1/2` vanishes *exactly* at `T = T_c`. -/
theorem curvature_half_eq_zero_iff (M : Model) (T : ℝ) :
    curvature M T (1 / 2) = 0 ↔ T = criticalTemperature M := by
  rw [curvature_half, criticalTemperature, sub_eq_zero]
  constructor
  · intro h
    rw [eq_div_iff (two_R_ne_zero M)]
    ring_nf at h ⊢
    linarith
  · intro h
    rw [h]
    have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
    field_simp
    ring

/-! ### Spinodal compositions -/

theorem spinodalHalfWidth_sq (M : Model) {T : ℝ}
    (h : 0 ≤ 1 - T / criticalTemperature M) :
    spinodalHalfWidth M T ^ 2 = 1 - T / criticalTemperature M := by
  rw [spinodalHalfWidth]
  exact Real.sq_sqrt h

theorem spinodalHalfWidth_mem (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) : spinodalHalfWidth M T ∈ Set.Ioo (0 : ℝ) 1 := by
  have hTc : 0 < criticalTemperature M := criticalTemperature_pos M hW
  have hratio_pos : 0 < T / criticalTemperature M := div_pos hT0 hTc
  have hratio_lt : T / criticalTemperature M < 1 := (div_lt_one hTc).mpr hT
  have hpos : 0 < 1 - T / criticalTemperature M := by linarith
  have hlt : 1 - T / criticalTemperature M < 1 := by linarith
  rw [spinodalHalfWidth]
  constructor
  · have hne : Real.sqrt (1 - T / criticalTemperature M) ≠ 0 := by
      intro hzero
      have hsq : Real.sqrt (1 - T / criticalTemperature M) ^ 2 = 0 := by rw [hzero]; ring
      rw [Real.sq_sqrt (le_of_lt hpos)] at hsq
      linarith
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
  · exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hlt)

theorem spinodal_compositions_mem (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    spinodalLower M T ∈ Set.Ioo (0 : ℝ) 1 ∧ spinodalUpper M T ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs := spinodalHalfWidth_mem M hW hT0 hT
  constructor
  · rw [spinodalLower_eq]
    constructor <;> linarith [hs.1, hs.2]
  · rw [spinodalUpper_eq]
    constructor <;> linarith [hs.1, hs.2]

theorem spinodal_order (M : Model) (T : ℝ) : spinodalLower M T ≤ spinodalUpper M T := by
  rw [spinodalLower_eq, spinodalUpper_eq, spinodalHalfWidth]
  have := Real.sqrt_nonneg (1 - T / criticalTemperature M)
  linarith

/-- The two spinodal compositions are symmetric about the critical composition. -/
theorem spinodal_symmetric (M : Model) (T : ℝ) :
    spinodalLower M T + spinodalUpper M T = 1 := by
  rw [spinodalLower_eq, spinodalUpper_eq]
  ring

/-- The complement `x (1 - x)` at either spinodal composition equals `RT/(2W)`. -/
theorem spinodal_complement (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    spinodalUpper M T * (1 - spinodalUpper M T) = M.constants.R * T / (2 * M.W) ∧
      spinodalLower M T * (1 - spinodalLower M T) = M.constants.R * T / (2 * M.W) := by
  have hTc : 0 < criticalTemperature M := criticalTemperature_pos M hW
  have hratio_lt : T / criticalTemperature M < 1 := (div_lt_one hTc).mpr hT
  have hnonneg : 0 ≤ 1 - T / criticalTemperature M := by linarith
  have hsq : spinodalHalfWidth M T ^ 2 = 1 - T / criticalTemperature M :=
    spinodalHalfWidth_sq M hnonneg
  have hkey : (1 - spinodalHalfWidth M T ^ 2) / 4 = M.constants.R * T / (2 * M.W) := by
    rw [hsq, criticalTemperature]
    have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
    have hWne : M.W ≠ 0 := ne_of_gt hW
    field_simp
    ring
  constructor
  · rw [spinodalUpper_eq]
    have hid : (1 + spinodalHalfWidth M T) / 2 * (1 - (1 + spinodalHalfWidth M T) / 2)
        = (1 - spinodalHalfWidth M T ^ 2) / 4 := by ring
    rw [hid, hkey]
  · rw [spinodalLower_eq]
    have hid : (1 - spinodalHalfWidth M T) / 2 * (1 - (1 - spinodalHalfWidth M T) / 2)
        = (1 - spinodalHalfWidth M T ^ 2) / 4 := by ring
    rw [hid, hkey]

/-- If `x(1-x) = RT/(2W)` then the curvature vanishes at `x`. -/
theorem curvature_eq_zero_of_complement (M : Model) (hW : 0 < M.W) (hT0 : 0 < T) {x : ℝ}
    (hprod : x * (1 - x) = M.constants.R * T / (2 * M.W)) : curvature M T x = 0 := by
  have hRT : M.constants.R * T ≠ 0 := ne_of_gt (mul_pos M.constants.R_pos hT0)
  have h2W : (2 : ℝ) * M.W ≠ 0 := by
    have h := hW
    positivity
  have hden : x * (1 - x) ≠ 0 := by
    rw [hprod]
    exact div_ne_zero hRT h2W
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  rw [curvature, hprod]
  field_simp
  ring

/-- Both spinodal compositions satisfy `g'' = 0`. -/
theorem spinodal_curvature_zero (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    curvature M T (spinodalUpper M T) = 0 ∧ curvature M T (spinodalLower M T) = 0 := by
  obtain ⟨h1, h2⟩ := spinodal_complement M hW hT0 hT
  exact ⟨curvature_eq_zero_of_complement M hW hT0 h1,
         curvature_eq_zero_of_complement M hW hT0 h2⟩


/-! ### Sign of the curvature above / below `T_c`, and for `W ≤ 0` -/

theorem curvature_pos_above_critical (M : Model) (hW : 0 < M.W)
    (hT : criticalTemperature M < T) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < curvature M T x := by
  have hTc : 0 < criticalTemperature M := criticalTemperature_pos M hW
  have hTpos : 0 < T := lt_trans hTc hT
  have hprod := mul_one_sub_pos hx
  have hle := mul_one_sub_le_quarter x
  have hRT : 0 < M.constants.R * T := mul_pos M.constants.R_pos hTpos
  have hkey : M.constants.R * T / (1 / 4) ≤ M.constants.R * T / (x * (1 - x)) :=
    div_le_div_of_nonneg_left (le_of_lt hRT) hprod hle
  have h4 : 0 < 4 * (M.constants.R * T) - 2 * M.W := by
    have h4R : 0 < 4 * M.constants.R := by
      have h := M.constants.R_pos
      linarith
    have hmul : (4 * M.constants.R) * criticalTemperature M < (4 * M.constants.R) * T :=
      mul_lt_mul_of_pos_left hT h4R
    have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
    have hTc_eq : (4 * M.constants.R) * criticalTemperature M = 2 * M.W := by
      rw [criticalTemperature]
      field_simp
      ring
    rw [hTc_eq] at hmul
    nlinarith [hmul]
  have h4' : 4 * (M.constants.R * T) = M.constants.R * T / (1 / 4) := by field_simp
  have hkey' : 4 * (M.constants.R * T) ≤ M.constants.R * T / (x * (1 - x)) := by
    rw [h4']
    exact hkey
  rw [curvature]
  linarith

theorem curvature_half_neg_below_critical (M : Model) (hW : 0 < M.W) (hT : 0 < T)
    (hT' : T < criticalTemperature M) : curvature M T (1 / 2) < 0 := by
  rw [curvature_half]
  have h4R : 0 < 4 * M.constants.R := by
    have h := M.constants.R_pos
    linarith
  have hmul : (4 * M.constants.R) * T < (4 * M.constants.R) * criticalTemperature M :=
    mul_lt_mul_of_pos_left hT' h4R
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  have hTc_eq : (4 * M.constants.R) * criticalTemperature M = 2 * M.W := by
    rw [criticalTemperature]
    field_simp
    ring
  rw [hTc_eq] at hmul
  nlinarith [hmul]

theorem curvature_pos_of_nonpos_interaction (M : Model) (hW : M.W ≤ 0) (hT : 0 < T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < curvature M T x := by
  have hprod := mul_one_sub_pos hx
  have hRT : 0 < M.constants.R * T := mul_pos M.constants.R_pos hT
  have hdiv : 0 < M.constants.R * T / (x * (1 - x)) := div_pos hRT hprod
  rw [curvature]
  linarith

end

end ChemLean.REGSOL
