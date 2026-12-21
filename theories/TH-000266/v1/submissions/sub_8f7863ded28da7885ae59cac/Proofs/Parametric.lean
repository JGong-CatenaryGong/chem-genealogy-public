import Proofs.Cumulants
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity

/-!
# Parametric Differentiation and Normalized NPT Moments

This file connects the normalized NPT weight on `FiberedNPT` with the
unnormalized volume integrals and establishes differentiation under the
phase-space (`dΓ`) and volume (`dV`) integral signs from explicit local
domination bounds via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

Main results:

* `FiberedNPT.meanEnthalpy_eq_div`, `FiberedNPT.secondMomentEnthalpy_eq_div` —
  the normalized first and second enthalpy moments equal `M₁ / Z` and `M₂ / Z`.
* `FiberedNPT.integral_nptDensity_eq_one` — normalization of the NPT weight.
* `FiberedNPT.varEnthalpy_nonneg` — `0 ≤ Var(𝓗)` from integrability of the
  zeroth, first, and second moments.
* `FiberedNPT.hasDerivAt_weightIntegral_of_dominated` and
  `FiberedNPT.hasDerivAt_firstMomentIntegral_of_dominated` — differentiation
  under the volume integral sign with fixed `p`, giving `W' = -M₁` and `M₁' = -M₂`.

本文件将 `FiberedNPT` 上的归一化 NPT 权重与未归一化体积积分联系起来，并由显式局部控制函数
经 `hasDerivAt_integral_of_dominated_loc_of_deriv_le` 建立相空间积分（`dΓ`）与体积积分（`dV`）
的积分号下求导：证明归一化一阶、二阶焓矩等于 `M₁/Z`、`M₂/Z`，NPT 权重归一化，`Var(𝓗) ≥ 0`，
以及固定 `p` 时 `W' = -M₁` 与 `M₁' = -M₂`。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

/-! ## Pointwise derivatives of Boltzmann factors -/

/-- Pointwise derivative of `b ↦ exp(-(b * E))`. -/
theorem hasDerivAt_boltzmann_exp (E b : ℝ) :
    HasDerivAt (fun b' => Real.exp (-(b' * E))) (-(E * Real.exp (-(b * E)))) b := by
  have hlin := ((hasDerivAt_id b).mul_const E).neg
  have h := hlin.exp
  convert h using 1 <;> simp [mul_comm]

/-- Pointwise derivative of `b ↦ exp(-(b * p * V))` at fixed `p` and `V`. -/
theorem hasDerivAt_volume_exp (p V b : ℝ) :
    HasDerivAt (fun b' => Real.exp (-(b' * p * V))) (-(p * V * Real.exp (-(b * p * V)))) b := by
  have hlin := (((hasDerivAt_id b).mul_const p).mul_const V).neg
  have h := hlin.exp
  convert h using 1 <;> simp [mul_comm]

/-- Pointwise derivative of `b ↦ H * exp(-(b * E))`. -/
theorem hasDerivAt_moment_integrand (H E b : ℝ) :
    HasDerivAt (fun b' => H * Real.exp (-(b' * E)))
      (-(H * E * Real.exp (-(b * E)))) b := by
  have h := (hasDerivAt_boltzmann_exp E b).const_mul H
  convert h using 1
  ring

/-! ## Normalized NPT weight and moment identities -/

namespace FiberedNPT

variable (F : FiberedNPT)

/-- Splitting the Boltzmann factor of the microscopic enthalpy:
    `exp(-β * 𝓗) = exp(-β * E_N) * exp(-β * p * V)`. -/
theorem exp_microEnthalpy (p V β : ℝ) (γ : F.Γ V) :
    Real.exp (-(β * F.microEnthalpy p V γ)) =
      Real.exp (-(β * F.energy V γ)) * Real.exp (-(β * p * V)) := by
  rw [← Real.exp_add]
  congr 1
  unfold microEnthalpy NPT.microEnthalpy
  ring

/-- For nonzero reference volume `V₀`, `V₀ * Δ_N(β, p)` equals the unnormalized
    volume integral `Z(β, p)`. -/
theorem V₀_mul_nptDelta {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p : ℝ) :
    V₀ * F.nptDelta V₀ β p = F.weightIntegral β p := by
  unfold nptDelta
  rw [← mul_assoc, mul_inv_cancel₀ hV₀, one_mul]

/-- Positivity of `Δ_N` is equivalent to positivity of the unnormalized volume
    integral when `V₀ > 0`. -/
theorem nptDelta_pos_iff_weightIntegral_pos {V₀ : ℝ} (hV₀ : 0 < V₀) (β p : ℝ) :
    0 < F.nptDelta V₀ β p ↔ 0 < F.weightIntegral β p := by
  unfold nptDelta
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hV₀)

/-- The normalized NPT density factors out the inverse partition integral. -/
theorem nptDensity_eq (F : FiberedNPT) {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p V : ℝ) (γ : F.Γ V) :
    F.nptDensity V₀ β p V γ =
      (F.weightIntegral β p)⁻¹ *
        (Real.exp (-(β * F.energy V γ)) * Real.exp (-(β * p * V))) := by
  unfold nptDensity
  rw [V₀_mul_nptDelta F hV₀, exp_microEnthalpy]

/-- The normalized mean enthalpy equals `M₁(β, p) / Z(β, p)`. -/
theorem meanEnthalpy_eq_div {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p : ℝ) :
    F.meanEnthalpy V₀ β p = F.firstMomentIntegral β p / F.weightIntegral β p := by
  unfold meanEnthalpy firstMomentIntegral
  have hinner : ∀ V : ℝ,
      (∫ γ, F.microEnthalpy p V γ * F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) =
        (F.weightIntegral β p)⁻¹ *
          (F.innerM1 V β p * Real.exp (-(β * p * V))) := by
    intro V
    have hfun : (fun γ => F.microEnthalpy p V γ * F.nptDensity V₀ β p V γ) =
        fun γ => (F.weightIntegral β p)⁻¹ *
          ((F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) *
            Real.exp (-(β * p * V))) := by
      funext γ
      rw [nptDensity_eq F hV₀]
      ring
    rw [hfun, integral_const_mul, integral_mul_const]
    rfl
  simp_rw [hinner]
  rw [integral_const_mul]
  exact (div_eq_inv_mul _ _).symm

/-- The normalized second enthalpy moment equals `M₂(β, p) / Z(β, p)`. -/
theorem secondMomentEnthalpy_eq_div {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p : ℝ) :
    F.secondMomentEnthalpy V₀ β p = F.secondMomentIntegral β p / F.weightIntegral β p := by
  unfold secondMomentEnthalpy secondMomentIntegral
  have hinner : ∀ V : ℝ,
      (∫ γ, (F.microEnthalpy p V γ) ^ 2 * F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) =
        (F.weightIntegral β p)⁻¹ *
          (F.innerM2 V β p * Real.exp (-(β * p * V))) := by
    intro V
    have hfun : (fun γ => (F.microEnthalpy p V γ) ^ 2 * F.nptDensity V₀ β p V γ) =
        fun γ => (F.weightIntegral β p)⁻¹ *
          (((F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ))) *
            Real.exp (-(β * p * V))) := by
      funext γ
      rw [nptDensity_eq F hV₀]
      ring
    rw [hfun, integral_const_mul, integral_mul_const]
    rfl
  simp_rw [hinner]
  rw [integral_const_mul]
  exact (div_eq_inv_mul _ _).symm

/-- The normalized NPT weight integrates to `1` over `(0, ∞) × Γ_N(V)` whenever
    the unnormalized volume integral is nonzero and integrable. -/
theorem integral_nptDensity_eq_one {V₀ : ℝ} (hV₀ : V₀ ≠ 0) {β p : ℝ}
    (hZ : F.weightIntegral β p ≠ 0)
    (_hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0)) :
    (∫ V in Set.Ioi 0, ∫ γ, F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) = 1 := by
  have hinner : ∀ V : ℝ,
      (∫ γ, F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) =
        (F.weightIntegral β p)⁻¹ * (F.canonicalZ V β * Real.exp (-(β * p * V))) := by
    intro V
    simp_rw [nptDensity_eq F hV₀]
    rw [integral_const_mul, integral_mul_const]
    rfl
  simp_rw [hinner]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hZ

/-- Expanding `innerM1` as the sum of the internal-energy moment and `p * V * Z_N`
    when the internal-energy Boltzmann factor and its energy moment are integrable
    on the fiber. -/
theorem innerM1_eq_add (V β p : ℝ)
    (hInt0 : Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hIntE : Integrable (fun γ => F.energy V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V)) :
    F.innerM1 V β p =
      (∫ γ, F.energy V γ * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)) +
        p * V * F.canonicalZ V β := by
  unfold innerM1 canonicalZ
  have hfun : (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) =
      fun γ => F.energy V γ * Real.exp (-(β * F.energy V γ)) +
        (p * V) * Real.exp (-(β * F.energy V γ)) := by
    funext γ
    unfold microEnthalpy NPT.microEnthalpy
    ring
  rw [hfun, integral_add hIntE (hInt0.const_mul (p * V)), integral_const_mul]

/-- Non-negativity of the NPT enthalpy variance from convergence of the required
    integrals and finiteness of the first and second moments.

    由相关积分收敛及一阶、二阶矩有限证明 NPT 焓方差非负。 -/
theorem varEnthalpy_nonneg {V₀ β p : ℝ} (hV₀ : 0 < V₀)
    (hWpos : 0 < F.nptDelta V₀ β p)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V)) :
    0 ≤ F.varEnthalpy V₀ β p := by
  have hZ : 0 < F.weightIntegral β p := (nptDelta_pos_iff_weightIntegral_pos F hV₀ β p).mp hWpos
  let c : ℝ := F.meanEnthalpy V₀ β p
  have hc : c = F.meanEnthalpy V₀ β p := rfl
  have hc_div : c = F.firstMomentIntegral β p / F.weightIntegral β p :=
    meanEnthalpy_eq_div F (ne_of_gt hV₀) β p
  have hfiber : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      (∫ γ, (F.microEnthalpy p V γ - c) ^ 2 * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)) =
        (F.innerM2 V β p - 2 * c * F.innerM1 V β p) + c ^ 2 * F.canonicalZ V β := by
    filter_upwards [hInner0, hInner1, hInner2] with V h0 h1 h2
    exact integral_centered_sq_mul h0 h1 h2
  have houter : (∫ V in Set.Ioi 0,
      ((F.innerM2 V β p - 2 * c * F.innerM1 V β p) + c ^ 2 * F.canonicalZ V β) *
        Real.exp (-(β * p * V))) =
      (F.secondMomentIntegral β p - 2 * c * F.firstMomentIntegral β p) +
        c ^ 2 * F.weightIntegral β p := by
    have hfun : (fun V => ((F.innerM2 V β p - 2 * c * F.innerM1 V β p) + c ^ 2 * F.canonicalZ V β) *
        Real.exp (-(β * p * V))) =
      fun V => (F.innerM2 V β p * Real.exp (-(β * p * V)) -
        (2 * c) * (F.innerM1 V β p * Real.exp (-(β * p * V)))) +
        c ^ 2 * (F.canonicalZ V β * Real.exp (-(β * p * V))) := by
      funext V
      ring
    rw [hfun]
    rw [integral_add (by exact hInt2.sub (hInt1.const_mul (2 * c))) (hInt0.const_mul (c ^ 2)),
      integral_sub hInt2 (hInt1.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    rfl
  have hnonneg : 0 ≤ F.secondMomentIntegral β p - 2 * c * F.firstMomentIntegral β p +
      c ^ 2 * F.weightIntegral β p := by
    rw [← houter]
    apply integral_nonneg_of_ae
    filter_upwards [hfiber] with V hV
    rw [← hV]
    apply mul_nonneg _ (Real.exp_pos _).le
    apply integral_nonneg
    intro γ
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hvar : F.varEnthalpy V₀ β p =
      (F.secondMomentIntegral β p - 2 * c * F.firstMomentIntegral β p +
        c ^ 2 * F.weightIntegral β p) / F.weightIntegral β p := by
    unfold varEnthalpy
    rw [secondMomentEnthalpy_eq_div F (ne_of_gt hV₀), ← hc, hc_div]
    field_simp
    ring
  rw [hvar]
  exact div_nonneg hnonneg hZ.le

/-! ## Differentiation under the phase-space and volume integral signs -/

/-- Differentiation under the inner phase-space integral `dΓ` for `Z_N(V, β)`,
    from a local integrable bound on `|E_N(Γ)| * exp(-b * E_N(Γ))`. -/
theorem hasDerivAt_canonicalZ_of_dominated (V β _p : ℝ) {s : Set ℝ} {boundZ : F.Γ V → ℝ}
    (hs : s ∈ 𝓝 β)
    (hInt : Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable (fun γ => Real.exp (-(b * F.energy V γ)))
      (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable (fun γ => F.energy V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V))
    (hBound : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      |F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundZ γ)
    (hBoundInt : Integrable boundZ (F.phaseMeasure V)) :
    HasDerivAt (fun b => F.canonicalZ V b)
      (-∫ γ, F.energy V γ * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)) β := by
  let F' : ℝ → F.Γ V → ℝ := fun b γ => -(F.energy V γ * Real.exp (-(b * F.energy V γ)))
  have hF'meas : AEStronglyMeasurable (F' β) (F.phaseMeasure V) := hDerivMeas.neg
  have hbound' : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s, ‖F' b γ‖ ≤ boundZ γ := by
    filter_upwards [hBound] with γ hγ b hb
    simpa [F', Real.norm_eq_abs, abs_mul, Real.abs_exp] using hγ b hb
  have hdiff : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      HasDerivAt (fun b' => Real.exp (-(b' * F.energy V γ))) (F' b γ) b :=
    ae_of_all _ (fun γ b _ => hasDerivAt_boltzmann_exp (F.energy V γ) b)
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := F.phaseMeasure V) (F := fun b γ => Real.exp (-(b * F.energy V γ)))
    (F' := F') (bound := boundZ) hs hMeas hInt hF'meas hbound' hBoundInt hdiff
  have hint_eq : (∫ γ, F' β γ ∂(F.phaseMeasure V)) =
      -∫ γ, F.energy V γ * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V) := by
    rw [show F' β = fun γ => -(F.energy V γ * Real.exp (-(β * F.energy V γ))) from rfl,
      integral_neg]
  rwa [hint_eq] at hder

/-- Differentiation under the outer volume integral for `weightIntegral` at fixed
    pressure `p`, given inner differentiability of `Z_N(V, b)` and an integrable
    outer dominator for the first-moment volume integrand. -/
theorem hasDerivAt_weightIntegral_of_dominated (β p : ℝ) {s : Set ℝ} {boundW : ℝ → ℝ}
    (hs : s ∈ 𝓝 β)
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun V => F.canonicalZ V b * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0)))
    (hInt : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInnerDeriv : ∀ V, ∀ b ∈ s, HasDerivAt (fun b' => F.canonicalZ V b')
      (-∫ γ, F.energy V γ * Real.exp (-(b * F.energy V γ)) ∂(F.phaseMeasure V)) b)
    (hInnerInt0 : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hInnerIntE : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => F.energy V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable
      (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (volume.restrict (Set.Ioi 0)))
    (hBound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      ‖-(F.innerM1 V b p * Real.exp (-(b * p * V)))‖ ≤ boundW V)
    (hBoundInt : IntegrableOn boundW (Set.Ioi 0)) :
    IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b => F.weightIntegral b p) (-F.firstMomentIntegral β p) β := by
  let F' : ℝ → ℝ → ℝ := fun b V => -(F.innerM1 V b p * Real.exp (-(b * p * V)))
  have hdiff : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      HasDerivAt (fun b' => F.canonicalZ V b' * Real.exp (-(b' * p * V))) (F' b V) b := by
    refine ae_of_all _ (fun V b hb => ?_)
    have hz := hInnerDeriv V b hb
    have hmul := hz.mul (hasDerivAt_volume_exp p V b)
    have hm1 := innerM1_eq_add F V b p (hInnerInt0 V b hb) (hInnerIntE V b hb)
    have hval : (-∫ γ, F.energy V γ * Real.exp (-(b * F.energy V γ)) ∂(F.phaseMeasure V)) *
        Real.exp (-(b * p * V)) +
        F.canonicalZ V b * (-(p * V * Real.exp (-(b * p * V)))) = F' b V := by
      rw [show F' b V = -(F.innerM1 V b p * Real.exp (-(b * p * V))) from rfl, hm1]
      ring
    rw [hval] at hmul
    exact hmul
  obtain ⟨hInt', hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0))
    (F := fun b V => F.canonicalZ V b * Real.exp (-(b * p * V)))
    (F' := F') (bound := boundW) hs hMeas hInt hDerivMeas.neg hBound hBoundInt hdiff
  have hint_eq : (∫ V in Set.Ioi 0, F' β V) = -F.firstMomentIntegral β p := by
    rw [show F' β = fun V => -(F.innerM1 V β p * Real.exp (-(β * p * V))) from rfl, integral_neg]
    rfl
  rw [hint_eq] at hder
  refine ⟨?_, hder⟩
  have hfun : -F' β = fun V => F.innerM1 V β p * Real.exp (-(β * p * V)) := by
    funext V
    simp [F']
  rw [← hfun]
  exact hInt'.neg

/-- Differentiation under the inner phase-space integral `dΓ` for `innerM1`. -/
theorem hasDerivAt_innerM1_of_dominated (V β p : ℝ) {s : Set ℝ} {boundM1 : F.Γ V → ℝ}
    (hs : s ∈ 𝓝 β)
    (hInt : Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V))
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable
      (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V))
    (hBound : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      |F.microEnthalpy p V γ * F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundM1 γ)
    (hBoundInt : Integrable boundM1 (F.phaseMeasure V)) :
    HasDerivAt (fun b => F.innerM1 V b p)
      (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))
        ∂(F.phaseMeasure V)) β := by
  let F' : ℝ → F.Γ V → ℝ := fun b γ =>
    -(F.microEnthalpy p V γ * F.energy V γ * Real.exp (-(b * F.energy V γ)))
  have hF'meas : AEStronglyMeasurable (F' β) (F.phaseMeasure V) := by
    have hfun : F' β = fun γ => -(F.energy V γ * F.microEnthalpy p V γ *
        Real.exp (-(β * F.energy V γ))) := by
      funext γ
      unfold F'
      ring
    rw [hfun]
    exact hDerivMeas.neg
  have hbound' : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s, ‖F' b γ‖ ≤ boundM1 γ := by
    filter_upwards [hBound] with γ hγ b hb
    simpa [F', Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm] using hγ b hb
  have hdiff : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      HasDerivAt (fun b' => F.microEnthalpy p V γ * Real.exp (-(b' * F.energy V γ)))
        (F' b γ) b :=
    ae_of_all _ (fun γ b _ => hasDerivAt_moment_integrand (F.microEnthalpy p V γ) (F.energy V γ) b)
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := F.phaseMeasure V)
    (F := fun b γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
    (F' := F') (bound := boundM1) hs hMeas hInt hF'meas hbound' hBoundInt hdiff
  have hint_eq : (∫ γ, F' β γ ∂(F.phaseMeasure V)) =
      -∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))
        ∂(F.phaseMeasure V) := by
    rw [show F' β = fun γ => -(F.microEnthalpy p V γ * F.energy V γ *
      Real.exp (-(β * F.energy V γ))) from rfl, integral_neg]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun γ => by
      unfold microEnthalpy NPT.microEnthalpy
      ring)
  rwa [hint_eq] at hder

/-- Differentiation under the outer volume integral for `firstMomentIntegral` at
    fixed pressure `p`, giving `M₁' = -M₂`. -/
theorem hasDerivAt_firstMomentIntegral_of_dominated (β p : ℝ) {s : Set ℝ} {boundM1 : ℝ → ℝ}
    (hs : s ∈ 𝓝 β)
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0)))
    (hInt : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInnerDeriv : ∀ V, ∀ b ∈ s, HasDerivAt (fun b' => F.innerM1 V b' p)
      (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) b)
    (_hInnerInt0 : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hInnerIntM1 : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
        (F.phaseMeasure V))
    (hInnerIntHE : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
        (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable
      (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (volume.restrict (Set.Ioi 0)))
    (hBound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      ‖-(F.innerM2 V b p * Real.exp (-(b * p * V)))‖ ≤ boundM1 V)
    (hBoundInt : IntegrableOn boundM1 (Set.Ioi 0)) :
    IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b => F.firstMomentIntegral b p) (-F.secondMomentIntegral β p) β := by
  let F' : ℝ → ℝ → ℝ := fun b V => -(F.innerM2 V b p * Real.exp (-(b * p * V)))
  have hdiff : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      HasDerivAt (fun b' => F.innerM1 V b' p * Real.exp (-(b' * p * V))) (F' b V) b := by
    refine ae_of_all _ (fun V b hb => ?_)
    have hm1 := hInnerDeriv V b hb
    have hmul := hm1.mul (hasDerivAt_volume_exp p V b)
    have htarget : (∫ γ, (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) =
        (∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
          ∂(F.phaseMeasure V)) + p * V * F.innerM1 V b p := by
      unfold innerM1
      rw [← integral_const_mul, ← integral_add (hInnerIntHE V b hb) ((hInnerIntM1 V b hb).const_mul (p * V))]
      apply integral_congr_ae
      exact ae_of_all _ (fun γ => by
        unfold microEnthalpy NPT.microEnthalpy
        ring)
    have hval : (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) * Real.exp (-(b * p * V)) +
        F.innerM1 V b p * (-(p * V * Real.exp (-(b * p * V)))) = F' b V := by
      rw [show F' b V = -(F.innerM2 V b p * Real.exp (-(b * p * V))) from rfl]
      unfold innerM2
      rw [htarget]
      ring
    rw [hval] at hmul
    exact hmul
  obtain ⟨hInt', hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0))
    (F := fun b V => F.innerM1 V b p * Real.exp (-(b * p * V)))
    (F' := F') (bound := boundM1) hs hMeas hInt hDerivMeas.neg hBound hBoundInt hdiff
  have hint_eq : (∫ V in Set.Ioi 0, F' β V) = -F.secondMomentIntegral β p := by
    rw [show F' β = fun V => -(F.innerM2 V β p * Real.exp (-(β * p * V))) from rfl, integral_neg]
    rfl
  rw [hint_eq] at hder
  refine ⟨?_, hder⟩
  have hfun : -F' β = fun V => F.innerM2 V β p * Real.exp (-(β * p * V)) := by
    funext V
    simp [F']
  rw [← hfun]
  exact hInt'.neg

end FiberedNPT

end NPT
