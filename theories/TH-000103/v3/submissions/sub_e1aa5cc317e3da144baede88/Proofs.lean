/-
  Proofs.lean -- modular lemmas for TH-000103 (SHG phase matching).
  No forbidden constructs; only the three standard Lean axioms are used.
-/
import Definitions
import Statements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 0

noncomputable section

namespace SHG

/-- At Δk = 0 the sinc argument vanishes, sinc 0 = 1, and I₂ = η I₁² L². -/
theorem shgIntensity_matched (eta I1 L : ℝ) :
    shgIntensity eta I1 L 0 = eta * I1 ^ 2 * L ^ 2 := by
  simp [shgIntensity]

/-- The same statement with the mismatch written through `deltaK`. -/
theorem shgIntensity_of_deltaK_zero (eta I1 L k1 k2 : ℝ) (h : deltaK k1 k2 = 0) :
    shgIntensity eta I1 L (deltaK k1 k2) = eta * I1 ^ 2 * L ^ 2 := by
  rw [h]
  exact shgIntensity_matched eta I1 L

/-- Key rewrite: L² sinc²(Δk L/2) = (4/Δk²) sin²(Δk L/2) for Δk ≠ 0.
    The L = 0 case is separate because the sinc argument is then zero. -/
theorem length_sq_mul_sinc_sq (dk L : ℝ) (hdk : dk ≠ 0) :
    L ^ 2 * (Real.sinc (dk * L / 2)) ^ 2 =
      (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2 := by
  by_cases hL : L = 0
  · subst L
    simp
  · have hx : dk * L / 2 ≠ 0 := by
      exact div_ne_zero (mul_ne_zero hdk hL) (by norm_num)
    rw [Real.sinc_of_ne_zero hx]
    field_simp [hdk, hL, hx]
    ring

/-- The undepleted-pump intensity rewritten in oscillatory (sin) form. -/
theorem shgIntensity_eq_sin_form (eta I1 dk L : ℝ) (hdk : dk ≠ 0) :
    shgIntensity eta I1 L dk =
      eta * I1 ^ 2 * (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2 := by
  calc
    shgIntensity eta I1 L dk
        = eta * I1 ^ 2 * (L ^ 2 * (Real.sinc (dk * L / 2)) ^ 2) := by
            unfold shgIntensity
            ring
    _ = eta * I1 ^ 2 * ((4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2) := by
            rw [length_sq_mul_sinc_sq dk L hdk]
    _ = eta * I1 ^ 2 * (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2 := by ring

/-- A nonzero integer multiple of π cannot be zero; used to justify the
    `sinc_of_ne_zero` branch at the zero-conversion locus. -/
theorem int_mul_pi_ne_zero (m : ℤ) (hm : m ≠ 0) : (m : ℝ) * Real.pi ≠ 0 := by
  intro hzero
  rcases mul_eq_zero.mp hzero with hm0 | hpi
  · exact hm (Int.cast_injective (α := ℝ) hm0)
  · exact Real.pi_ne_zero hpi

/-- At Δk L / 2 = m π with m ≠ 0 the sinc factor vanishes, hence I₂ = 0. -/
theorem shgIntensity_zero_of_phaseMismatchZero (eta I1 dk L : ℝ) (hdk : dk ≠ 0)
    (hz : PhaseMismatchZero dk L) : shgIntensity eta I1 L dk = 0 := by
  rcases hz with ⟨m, hm, hmL⟩
  have hx : dk * L / 2 ≠ 0 := by
    rw [hmL]
    exact int_mul_pi_ne_zero m hm
  have hsinc : Real.sinc (dk * L / 2) = 0 := by
    rw [Real.sinc_of_ne_zero hx, hmL]
    simp [Real.sin_int_mul_pi]
  simp [shgIntensity, hsinc]

/-- Bounded oscillatory conversion under fixed nonzero mismatch. -/
theorem shgIntensity_abs_le_mismatch (eta I1 dk : ℝ) (hdk : dk ≠ 0) (L : ℝ) :
    |shgIntensity eta I1 L dk| ≤ |eta| * I1 ^ 2 * 4 / dk ^ 2 := by
  rw [shgIntensity_eq_sin_form eta I1 dk L hdk]
  let F : ℝ := |eta| * I1 ^ 2 * (4 / dk ^ 2)
  have hF : 0 ≤ F := by
    dsimp [F]
    positivity
  have hsin : (Real.sin (dk * L / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc
    |eta * I1 ^ 2 * (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2|
        = F * (Real.sin (dk * L / 2)) ^ 2 := by
            dsimp [F]
            rw [abs_mul, abs_mul, abs_mul]
            rw [abs_of_nonneg (sq_nonneg I1),
                abs_of_nonneg (by positivity : 0 ≤ 4 / dk ^ 2),
                abs_of_nonneg (sq_nonneg (Real.sin (dk * L / 2)))]
    _ ≤ F * 1 := mul_le_mul_of_nonneg_left hsin hF
    _ = |eta| * I1 ^ 2 * 4 / dk ^ 2 := by
            dsimp [F]
            ring

/-- Non-vacuity: an explicit matched value and an explicit mismatch zero. -/
theorem shg_nontrivial_witness : NontrivialityStatement := by
  constructor
  · norm_num [shgIntensity]
  · refine ⟨Real.pi, Real.pi_ne_zero, ?_⟩
    exact shgIntensity_zero_of_phaseMismatchZero 1 2 2 Real.pi (by norm_num)
      ⟨1, by norm_num, by ring⟩

/-- Strict quadratic growth at phase matching (not a definition expansion). -/
theorem shg_quadratic_growth (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (h12 : L1 < L2) :
    shgIntensity 1 1 L1 0 < shgIntensity 1 1 L2 0 := by
  simp [shgIntensity]
  have hL2 : 0 < L2 := lt_of_le_of_lt hL1 h12
  nlinarith [mul_pos (sub_pos.mpr h12) (add_pos_of_nonneg_of_pos hL1 hL2)]

end SHG
