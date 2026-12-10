import Proofs

/-!
# Statement bundle: fluorescence anisotropy and the Perrin relation
-/

namespace ANISO

/-- **Main result bundle.**

1. Perrin relation `r̄ = r₀θ/(τ+θ)` for isotropic rotational diffusion.
2. Standard form `r̄ = r₀/(1 + τ/θ)`.
3. Reciprocal form `1/r̄ = (1/r₀)(1 + τ/θ)` for `r₀ ≠ 0`.
4. Fundamental anisotropy bounds `−1/5 ≤ r₀ ≤ 2/5`.
5. Anisotropy bounds `−1/2 ≤ r ≤ 1` for nonnegative intensities. -/
theorem Result :
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho * theta / (tau + theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho / (1 + tau / theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 → rho ≠ 0 →
        1 / steadyAnisotropy I0 tau rho theta = (1 / rho) * (1 + tau / theta)) ∧
    (∀ beta : ℝ, -(1 / 5) ≤ r0 beta ∧ r0 beta ≤ 2 / 5) ∧
    (∀ (Ipar Iperp : ℝ), 0 ≤ Ipar → 0 ≤ Iperp → 0 < Ipar + 2 * Iperp →
        -(1 / 2) ≤ anisotropy Ipar Iperp ∧ anisotropy Ipar Iperp ≤ 1) :=
  ⟨steady_perrin, steady_perrin_form, perrin_reciprocal, r0_bounds, anisotropy_bounds⟩

end ANISO
