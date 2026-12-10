import Statements

/-!
# Perrin rotational-diffusion relation: entry point
-/

namespace ANISO

/-- Entry-point alias of the main statement bundle. -/
theorem Theory_result :
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho * theta / (tau + theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho / (1 + tau / theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 → rho ≠ 0 →
        1 / steadyAnisotropy I0 tau rho theta = (1 / rho) * (1 + tau / theta)) :=
  ⟨steady_perrin, steady_perrin_form, perrin_reciprocal⟩

end ANISO
