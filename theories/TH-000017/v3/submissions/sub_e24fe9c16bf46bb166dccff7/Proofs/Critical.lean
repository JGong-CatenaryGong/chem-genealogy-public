import Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FloryHuggins

theorem critical_iff (N φ χ : ℝ) (hN : 0 < N) (hφ : 0 < φ) (hu : φ < 1) :
    critical N φ χ ↔ φ = 1 / (1 + Real.sqrt N) ∧ χ = (1 / 2) * (1 + 1 / Real.sqrt N)^2 := by
  let s := Real.sqrt N
  have hs : 0 < s := Real.sqrt_pos.2 hN
  have hsN : s^2 = N := Real.sq_sqrt hN.le
  have hd : 0 < 1 + s := by linarith
  have hv : 0 < 1 - φ := by linarith
  have third : (f₃ N φ).val = 0 ↔ s * φ = 1 - φ := by
    change 1 / (1 - φ)^2 - 1 / (N * φ^2) = 0 ↔ _
    constructor
    · intro eqn
      field_simp [hv.ne', hφ.ne', hN.ne'] at eqn
      rw [← hsN] at eqn
      have he : (s * φ)^2 = (1 - φ)^2 := by nlinarith only [eqn]
      exact (sq_eq_sq₀ (mul_pos hs hφ).le hv.le).mp he
    · intro eqn
      rw [← eqn, ← hsN, mul_pow]
      ring
  have second (hp : φ = 1 / (1+s)) : (f₂ N φ χ).val = 0 ↔ χ = (1/2) * (1+1/s)^2 := by
    have hc : 1 - φ = s / (1+s) := by rw [hp]; field_simp [hd.ne']; ring
    change 1 / (1 - φ) + 1 / (N * φ) - 2 * χ = 0 ↔ _
    rw [hc, hp, ← hsN]
    field_simp [hs.ne', hd.ne']; constructor <;> intro eqn <;> nlinarith only [eqn]
  constructor
  · rintro ⟨curv, skew⟩
    have hp : φ = 1 / (1+s) := (eq_div_iff hd.ne').2 (by linarith [third.mp skew])
    exact ⟨hp, (second hp).mp curv⟩
  · rintro ⟨hp, hc⟩
    refine ⟨(second hp).mpr hc, third.mpr ?_⟩
    have eqn := (eq_div_iff hd.ne').mp hp
    linarith

theorem asymmetric_witness : (0 : ℝ) < 1/3 ∧ (1 : ℝ)/3 < 1 ∧ critical 4 (1/3) (9/8) := by
  norm_num [critical, f₂, f₃, ChemLean.Kernel.Quantity.ofReal]

end FloryHuggins
