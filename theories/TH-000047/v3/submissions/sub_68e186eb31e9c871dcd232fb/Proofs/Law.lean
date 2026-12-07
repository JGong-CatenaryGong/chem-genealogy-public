import Statements

namespace MarkHouwink
open Real

theorem viscosity_pos {K a m : ℝ} (hK : 0 < K) (hm : 0 < m) :
    0 < viscosity K a m := mul_pos hK (rpow_pos_of_pos hm a)

theorem log_iff {K a m η : ℝ} (hK : 0 < K) (hm : 0 < m) (hη : 0 < η) :
    η = viscosity K a m ↔ log η = log K + a * log m := by
  have h : log (viscosity K a m) = log K + a * log m := by
    rw [viscosity, log_mul hK.ne' (rpow_pos_of_pos hm a).ne', log_rpow hm]
  rw [← h]
  exact ⟨congrArg log, log_injOn_pos hη (viscosity_pos hK hm)⟩

theorem strictMono {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    StrictMonoOn (viscosity K a) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact mul_lt_mul_of_pos_left (rpow_lt_rpow (le_of_lt hx) hxy ha) hK

theorem recover {K a m₁ m₂ η₁ η₂ : ℝ} (hK : 0 < K) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (hne : m₁ ≠ m₂) (e₁ : η₁ = viscosity K a m₁)
    (e₂ : η₂ = viscosity K a m₂) :
    (log η₂ - log η₁) / (log m₂ - log m₁) = a ∧ η₁ / m₁ ^ a = K := by
  subst η₁
  subst η₂
  have H (m : ℝ) (hm : 0 < m) :
      log (viscosity K a m) = (logResponse K a).response (log m) := by
    simpa [logResponse, ChemLean.Kernel.AffineResponse.response, add_comm] using
      (log_iff hK hm (viscosity_pos hK hm)).mp (rfl : viscosity K a m = _)
  rw [H _ h₁, H _ h₂]
  exact ⟨(logResponse K a).two_point_slope (fun e => hne (log_injOn_pos h₁ h₂ e)),
    mul_div_cancel_right₀ _ (rpow_pos_of_pos h₁ a).ne'⟩

theorem unique_parameters {K L a b m₁ m₂ η₁ η₂ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hne : m₁ ≠ m₂)
    (e₁ : η₁ = viscosity K a m₁) (e₂ : η₂ = viscosity K a m₂)
    (f₁ : η₁ = viscosity L b m₁) (f₂ : η₂ = viscosity L b m₂) :
    a = b ∧ K = L := by
  obtain ⟨p,q⟩ := recover hK h₁ h₂ hne e₁ e₂
  obtain ⟨r,s⟩ := recover hL h₁ h₂ hne f₁ f₂
  have hab := p.symm.trans r
  rw [← hab] at s
  exact ⟨hab, q.symm.trans s⟩

theorem witness : viscosity 1 1 1 < viscosity 1 1 2 :=
  strictMono (by norm_num : (0:ℝ) < 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MarkHouwink

