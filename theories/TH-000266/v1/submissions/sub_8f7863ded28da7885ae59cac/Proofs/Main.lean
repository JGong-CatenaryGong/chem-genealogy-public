import Proofs.Parametric

/-!
# Main NPT Fluctuation–Response Theorems and Reference-Volume Invariance

This file proves the identities stated in Theory Card TH-000266:

1. `NPT.npt_mean_enthalpy_eq_neg_deriv_logDelta` — `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`.
2. `NPT.npt_var_enthalpy_eq_second_deriv_logDelta` — `Var(𝓗) = ∂²β ln Δ_N |ₚ`.
3. `NPT.npt_var_enthalpy_nonneg` — `Var(𝓗) ≥ 0` (and `∂²β ln Δ_N |ₚ ≥ 0`).
4. `NPT.npt_heatCapacityP_eq_var_div` — `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`.
5. `NPT.nptDelta_rescale_referenceVolume` and companions — changing the fixed
   reference volume `V₀` to `c * V₀` (`c > 0`) multiplies `Δ_N` by `c⁻¹` and
   leaves `⟨𝓗⟩`, `Var(𝓗)`, `∂β ln Δ_N`, `∂²β ln Δ_N`, and `C_p` unchanged.
6. `NPT.npt_main` — the bundled explicit-hypothesis main theorem.
7. `NPT.FiberedNPT.DominatedRegularity` and `DominatedRegularity.npt_main` —
   a bundled interface carrying explicit local domination bounds that discharge
   differentiation under the `dΓ` and `dV` integral signs, with the unpacking
   theorem `DominatedRegularity.npt_main`.

本文件证明理论卡 TH-000266 的恒等式：平均焓等于 `-∂β ln Δ_N`、焓方差等于 `∂²β ln Δ_N`
且非负、定压热容 `C_p = Var(𝓗)/(kB*T²)`，以及改变固定参考体积 `V₀` 仅将 `Δ_N` 乘以常数
而不改变上述响应量；并给出显式假设主定理 `NPT.npt_main` 与携带局部控制条件的
`DominatedRegularity` 接口及其解包定理。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

variable (F : FiberedNPT)

/-! ## First and second enthalpy response identities -/

/-- Mean microscopic enthalpy as minus the isobaric `β`-derivative of `ln Δ_N`:
    `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`.

    平均微观焓等于 `-∂β ln Δ_N |ₚ`。 -/
theorem npt_mean_enthalpy_eq_neg_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β := by
  have hW : ∀ b ∈ s, F.weightIntegral b p ≠ 0 := fun b hb =>
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ b p).mp (hWpos b hb))
  have hlogW := hasDerivAt_log_partition hs hso hW h1
  have hV₀' : V₀⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hV₀)
  have heq : (fun b => Real.log (F.nptDelta V₀ b p)) =ᶠ[𝓝 β]
      fun b => Real.log V₀⁻¹ + Real.log (F.weightIntegral b p) := by
    filter_upwards [hs] with b hb
    unfold FiberedNPT.nptDelta
    exact Real.log_mul hV₀' (hW b hb)
  have hlogΔ : HasDerivAt (fun b => Real.log (F.nptDelta V₀ b p))
      (-(F.firstMomentIntegral β p / F.weightIntegral β p)) β := by
    have hadd := hlogW.add_const (Real.log V₀⁻¹)
    exact hadd.congr_of_eventuallyEq (by
      filter_upwards [heq] with b hb
      rw [hb, add_comm])
  rw [hlogΔ.deriv, FiberedNPT.meanEnthalpy_eq_div F (ne_of_gt hV₀)]
  ring

/-- Enthalpy variance as the second isobaric `β`-derivative of `ln Δ_N`:
    `Var(𝓗) = ∂²β ln Δ_N |ₚ`.

    焓方差等于 `∂²β ln Δ_N |ₚ`。 -/
theorem npt_var_enthalpy_eq_second_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β := by
  have hW : ∀ b ∈ s, F.weightIntegral b p ≠ 0 := fun b hb =>
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ b p).mp (hWpos b hb))
  have hsecond := hasDerivAt_deriv_log_partition (M2 := fun b => F.secondMomentIntegral b p) hs hso hW h1 h2
  have hV₀' : V₀⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hV₀)
  have hderiv_eq : deriv (fun b => Real.log (F.nptDelta V₀ b p)) =ᶠ[𝓝 β]
      deriv (fun b => Real.log (F.weightIntegral b p)) := by
    filter_upwards [hs] with b hb
    have hs_b : s ∈ 𝓝 b := hso.mem_nhds hb
    have hlogW := (h1 b hb).log (hW b hb)
    have heq : (fun b' => Real.log (F.nptDelta V₀ b' p)) =ᶠ[𝓝 b]
        fun b' => Real.log V₀⁻¹ + Real.log (F.weightIntegral b' p) := by
      filter_upwards [hs_b] with b' hb'
      unfold FiberedNPT.nptDelta
      exact Real.log_mul hV₀' (hW b' hb')
    have hadd : HasDerivAt (fun b' => Real.log (F.nptDelta V₀ b' p))
        (-F.firstMomentIntegral b p / F.weightIntegral b p) b :=
      (hlogW.add_const (Real.log V₀⁻¹)).congr_of_eventuallyEq (by
        filter_upwards [heq] with b' hb'
        rw [hb', add_comm])
    rw [hadd.deriv, hlogW.deriv]
  have hvar_eq : F.varEnthalpy V₀ β p =
      F.secondMomentIntegral β p / F.weightIntegral β p -
        (F.firstMomentIntegral β p / F.weightIntegral β p) ^ 2 := by
    unfold FiberedNPT.varEnthalpy
    rw [F.secondMomentEnthalpy_eq_div (ne_of_gt hV₀), F.meanEnthalpy_eq_div (ne_of_gt hV₀)]
  have hcongr := hsecond.congr_of_eventuallyEq hderiv_eq
  rw [hvar_eq]
  exact hcongr.deriv.symm

/-- Mean enthalpy satisfies `∂β ⟨𝓗⟩ = -Var(𝓗)` at fixed `p`. -/
theorem npt_hasDerivAt_meanEnthalpy_beta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    HasDerivAt (fun b => F.meanEnthalpy V₀ b p) (-F.varEnthalpy V₀ β p) β := by
  have hW : ∀ b ∈ s, F.weightIntegral b p ≠ 0 := fun b hb =>
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ b p).mp (hWpos b hb))
  have hmean := hasDerivAt_meanH_of_boltzmann (M2 := fun b => F.secondMomentIntegral b p) hs hso hW h1 h2
  have hvar_eq : F.varEnthalpy V₀ β p =
      F.secondMomentIntegral β p / F.weightIntegral β p -
        (F.firstMomentIntegral β p / F.weightIntegral β p) ^ 2 := by
    unfold FiberedNPT.varEnthalpy
    rw [F.secondMomentEnthalpy_eq_div (ne_of_gt hV₀), F.meanEnthalpy_eq_div (ne_of_gt hV₀)]
  rw [hvar_eq]
  have hfun : (fun b => F.meanEnthalpy V₀ b p) =
      fun b => F.firstMomentIntegral b p / F.weightIntegral b p := by
    funext b
    exact F.meanEnthalpy_eq_div (ne_of_gt hV₀) b p
  rw [hfun]
  exact hmean

/-- Constant-pressure heat capacity equals `Var(𝓗) / (kB * T²)`:
    `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗) / (kB * T²)`.

    定压热容等于 `Var(𝓗) / (kB * T²)`。 -/
theorem npt_heatCapacityP_eq_var_div {V₀ β p kB T : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) := by
  have hmean := npt_hasDerivAt_meanEnthalpy_beta F hV₀ hs hso hWpos h1 h2
  have hcp := hasDerivAt_heatCapacity_of_mean hmean hβ hkB hT
  exact hcp.deriv

/-- Non-negativity of enthalpy variance and of `∂²β ln Δ_N |ₚ` under convergence
    of the required integrals and finite first and second moments.

    在相关积分收敛、一阶与二阶矩有限时，焓方差与 `∂²β ln Δ_N |ₚ` 均非负。 -/
theorem npt_var_enthalpy_nonneg {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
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
    0 ≤ F.varEnthalpy V₀ β p ∧
      0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β := by
  have hvar := F.varEnthalpy_nonneg hV₀ (hWpos β (mem_of_mem_nhds hs)) hInt0 hInt1 hInt2
    hInner0 hInner1 hInner2
  refine ⟨hvar, ?_⟩
  rw [← npt_var_enthalpy_eq_second_deriv_logDelta F hV₀ hs hso hWpos h1 h2]
  exact hvar

/-! ## Invariance under changing the fixed reference volume `V₀` -/

/-- Changing the fixed reference volume `V₀` to `c * V₀` multiplies `Δ_N(β, p)`
    by `c⁻¹`: `Δ_N^{(c V₀)}(β, p) = c⁻¹ * Δ_N^{(V₀)}(β, p)`.

    将固定参考体积 `V₀` 改为 `c * V₀` 会把 `Δ_N(β, p)` 乘以 `c⁻¹`。 -/
theorem nptDelta_rescale_referenceVolume (V₀ c β p : ℝ) :
    F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p := by
  unfold FiberedNPT.nptDelta
  rw [mul_inv, mul_assoc]

/-- For `c > 0`, `ln Δ_N` shifts by the additive constant `ln c⁻¹` wherever
    `Δ_N ≠ 0`. -/
theorem npt_logDelta_rescale_referenceVolume {V₀ c β p : ℝ} (hc : 0 < c)
    (hΔ : F.nptDelta V₀ β p ≠ 0) :
    F.logDelta (c * V₀) p β = Real.log c⁻¹ + F.logDelta V₀ p β := by
  unfold FiberedNPT.logDelta
  rw [nptDelta_rescale_referenceVolume, Real.log_mul (inv_ne_zero (ne_of_gt hc)) hΔ]

/-- Changing `V₀` to `c * V₀` (`c ≠ 0`) leaves the mean enthalpy `⟨𝓗⟩` unchanged. -/
theorem npt_meanEnthalpy_rescale_referenceVolume {V₀ c β p : ℝ} (hV₀ : V₀ ≠ 0)
    (hc : c ≠ 0) :
    F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p := by
  rw [F.meanEnthalpy_eq_div (mul_ne_zero hc hV₀), F.meanEnthalpy_eq_div hV₀]

/-- Changing `V₀` to `c * V₀` (`c ≠ 0`) leaves the enthalpy variance `Var(𝓗)`
    unchanged. -/
theorem npt_varEnthalpy_rescale_referenceVolume {V₀ c β p : ℝ} (hV₀ : V₀ ≠ 0)
    (hc : c ≠ 0) :
    F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p := by
  unfold FiberedNPT.varEnthalpy
  rw [F.secondMomentEnthalpy_eq_div (mul_ne_zero hc hV₀),
    F.secondMomentEnthalpy_eq_div hV₀,
    npt_meanEnthalpy_rescale_referenceVolume F hV₀ hc]

/-- Changing `V₀` to `c * V₀` (`c ≠ 0`) leaves the constant-pressure heat
    capacity `C_p` unchanged. -/
theorem npt_heatCapacityP_rescale_referenceVolume {V₀ c kB p T : ℝ} (hV₀ : V₀ ≠ 0)
    (hc : c ≠ 0) :
    F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T := by
  unfold FiberedNPT.heatCapacityP
  congr 1
  funext T'
  exact npt_meanEnthalpy_rescale_referenceVolume F hV₀ hc

/-- For `c > 0`, `∂β ln Δ_N` is unchanged on any neighborhood where `Δ_N ≠ 0`. -/
theorem npt_deriv_logDelta_rescale_referenceVolume {V₀ c β p : ℝ} {s : Set ℝ}
    (hc : 0 < c) (hs : s ∈ 𝓝 β) (_hso : IsOpen s)
    (hW : ∀ b ∈ s, F.nptDelta V₀ b p ≠ 0) :
    deriv (fun b => F.logDelta (c * V₀) p b) β = deriv (fun b => F.logDelta V₀ p b) β := by
  have hEq : (fun b => F.logDelta (c * V₀) p b) =ᶠ[𝓝 β]
      fun b => Real.log c⁻¹ + F.logDelta V₀ p b := by
    filter_upwards [hs] with b hb
    exact npt_logDelta_rescale_referenceVolume F hc (hW b hb)
  rw [hEq.deriv_eq]
  simpa only [add_comm] using
    congrFun (deriv_add_const' (f := fun b => F.logDelta V₀ p b) (Real.log c⁻¹)) β

/-- For `c > 0`, `∂²β ln Δ_N` is unchanged on any open neighborhood where
    `Δ_N ≠ 0`. -/
theorem npt_second_deriv_logDelta_rescale_referenceVolume {V₀ c β p : ℝ} {s : Set ℝ}
    (hc : 0 < c) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hW : ∀ b ∈ s, F.nptDelta V₀ b p ≠ 0) :
    deriv (fun b => deriv (fun b' => F.logDelta (c * V₀) p b') b) β =
      deriv (fun b => deriv (fun b' => F.logDelta V₀ p b') b) β := by
  have hEq : deriv (fun b => F.logDelta (c * V₀) p b) =ᶠ[𝓝 β]
      deriv (fun b => F.logDelta V₀ p b) := by
    filter_upwards [hs] with b hb
    exact npt_deriv_logDelta_rescale_referenceVolume F hc (hso.mem_nhds hb) hso hW
  exact hEq.deriv_eq

/-! ## Bundled main theorems -/

/-- **Main theorem (explicit hypotheses).**
    Under the Theory Card's assumptions — fixed `N` and `p`, positive reference
    volume `V₀`, convergence of the required integrals, finite first and second
    moments, and differentiability under the integral sign on an open
    neighborhood of `β = 1/(kB*T)` — the NPT enthalpy fluctuation–response
    identities hold, `Var(𝓗) ≥ 0`, `C_p = Var(𝓗)/(kB*T²)`, and changing `V₀`
    to any `c * V₀` (`c > 0`) leaves `⟨𝓗⟩` and `Var(𝓗)` invariant.

    **主定理（显式假设）。** 在理论卡假设下（固定 `N,p`，参考体积 `V₀ > 0`，相关积分收敛，
    一阶与二阶矩有限，且在 `β = 1/(kB*T)` 的某开邻域内可在积分号下求导），NPT 焓涨落–响应
    恒等式成立，`Var(𝓗) ≥ 0`，`C_p = Var(𝓗)/(kB*T²)`，且将 `V₀` 改为任意 `c * V₀`（`c > 0`）
    保持 `⟨𝓗⟩` 与 `Var(𝓗)` 不变。 -/
theorem npt_main {V₀ β p kB T : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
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
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β ∧
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    0 ≤ F.varEnthalpy V₀ β p ∧
    0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) ∧
    ∀ c : ℝ, 0 < c →
      F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p ∧
      F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p ∧
      F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p ∧
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T := by
  refine ⟨npt_mean_enthalpy_eq_neg_deriv_logDelta F hV₀ hs hso hWpos h1,
    npt_var_enthalpy_eq_second_deriv_logDelta F hV₀ hs hso hWpos h1 h2, ?_⟩
  obtain ⟨hv, hdv⟩ := npt_var_enthalpy_nonneg F hV₀ hs hso hWpos h1 h2 hInt0 hInt1 hInt2
    hInner0 hInner1 hInner2
  refine ⟨hv, hdv, npt_heatCapacityP_eq_var_div F hV₀ hkB hT hβ hs hso hWpos h1 h2, ?_⟩
  intro c hc
  exact ⟨nptDelta_rescale_referenceVolume F V₀ c β p,
    npt_meanEnthalpy_rescale_referenceVolume F (ne_of_gt hV₀) (ne_of_gt hc),
    npt_varEnthalpy_rescale_referenceVolume F (ne_of_gt hV₀) (ne_of_gt hc),
    npt_heatCapacityP_rescale_referenceVolume F (ne_of_gt hV₀) (ne_of_gt hc)⟩

namespace FiberedNPT

/-- Bundled local domination and regularity conditions on an open neighborhood
    `s` of `β` at fixed pressure `p` and reference volume `V₀`.

    These are explicit sufficient conditions discharging convergence, finite
    moments, and differentiation under both the phase-space (`dΓ`) and volume
    (`dV`) integral signs on `s`. All fields are ordinary projections; see
    `DominatedRegularity.npt_main` for the unpacking theorem.

    在开邻域 `s` 上、固定压力 `p` 与参考体积 `V₀` 的局部控制与正则性条件打包结构。
    这些字段给出 `s` 上积分收敛、矩有限以及 `dΓ` 与 `dV` 积分号下求导的充分条件；
    所有字段均为普通投影，解包定理见 `DominatedRegularity.npt_main`。 -/
structure DominatedRegularity (F : FiberedNPT) (V₀ β p : ℝ) (s : Set ℝ) where
  /-- Reference volume is positive. -/
  V₀_pos : 0 < V₀
  /-- `s` is a neighborhood of `β`. -/
  mem_nhds : s ∈ 𝓝 β
  /-- `s` is open. -/
  isOpen : IsOpen s
  /-- `Δ_N(b, p) > 0` throughout `s`. -/
  delta_pos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p
  /-- Inner Boltzmann factor integrable on `s` for every `V`. -/
  innerZ_int : ∀ b ∈ s, ∀ V, Integrable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner Boltzmann factor measurable on `s` for every `V`. -/
  innerZ_meas : ∀ b ∈ s, ∀ V,
    AEStronglyMeasurable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner energy-moment integrand integrable on `s` for every `V`. -/
  innerE_int : ∀ b ∈ s, ∀ V,
    Integrable (fun γ => F.energy V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner energy-moment integrand measurable on `s` for every `V`. -/
  innerE_meas : ∀ b ∈ s, ∀ V,
    AEStronglyMeasurable (fun γ => F.energy V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner dominator for `Z_N(V, b)`. -/
  boundZ : ∀ V, F.Γ V → ℝ
  /-- Inner domination bound for `Z_N(V, b)` on `s`. -/
  innerZ_bound : ∀ V, ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
    |F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundZ V γ
  /-- Inner dominator integrable for every `V`. -/
  boundZ_int : ∀ V, Integrable (boundZ V) (F.phaseMeasure V)
  /-- Inner first-moment integrand integrable on `s` for every `V`. -/
  innerM1_int : ∀ b ∈ s, ∀ V, Integrable
    (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner first-moment integrand measurable on `s` for every `V`. -/
  innerM1_meas : ∀ b ∈ s, ∀ V, AEStronglyMeasurable
    (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner `H * E` moment integrand integrable on `s` for every `V`. -/
  innerHE_int : ∀ b ∈ s, ∀ V, Integrable
    (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner `H * E` moment integrand measurable on `s` for every `V`. -/
  innerHE_meas : ∀ b ∈ s, ∀ V, AEStronglyMeasurable
    (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
    (F.phaseMeasure V)
  /-- Inner dominator for `innerM1`. -/
  boundInnerM1 : ∀ V, F.Γ V → ℝ
  /-- Inner domination bound for `innerM1` on `s`. -/
  innerM1_bound : ∀ V, ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
    |F.microEnthalpy p V γ * F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundInnerM1 V γ
  /-- Inner `innerM1` dominator integrable for every `V`. -/
  boundInnerM1_int : ∀ V, Integrable (boundInnerM1 V) (F.phaseMeasure V)
  /-- Outer volume integrand for `Z` measurable on `s`. -/
  outerW_meas : ∀ b ∈ s, AEStronglyMeasurable
    (fun V => F.canonicalZ V b * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0))
  /-- Outer volume integrand for `Z` integrable on `s`. -/
  outerW_int : ∀ b ∈ s, IntegrableOn (fun V => F.canonicalZ V b * Real.exp (-(b * p * V))) (Set.Ioi 0)
  /-- Outer dominator for `weightIntegral`. -/
  boundW : ℝ → ℝ
  /-- Outer domination bound for `weightIntegral` on `s`. -/
  outerW_bound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
    ‖-(F.innerM1 V b p * Real.exp (-(b * p * V)))‖ ≤ boundW V
  /-- Outer dominator integrable on `Ioi 0`. -/
  boundW_int : IntegrableOn boundW (Set.Ioi 0)
  /-- Outer volume integrand for `M₁` measurable on `s`. -/
  outerM1_meas : ∀ b ∈ s, AEStronglyMeasurable
    (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0))
  /-- Outer volume integrand for `M₁` integrable on `s`. -/
  outerM1_int : ∀ b ∈ s, IntegrableOn (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0)
  /-- Outer dominator for `firstMomentIntegral`. -/
  boundOuterM1 : ℝ → ℝ
  /-- Outer domination bound for `firstMomentIntegral` on `s`. -/
  outerM1_bound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
    ‖-(F.innerM2 V b p * Real.exp (-(b * p * V)))‖ ≤ boundOuterM1 V
  /-- Outer `M₁` dominator integrable on `Ioi 0`. -/
  boundOuterM1_int : IntegrableOn boundOuterM1 (Set.Ioi 0)
  /-- Outer volume integrand for `M₂` measurable on `s`. -/
  outerM2_meas : ∀ b ∈ s, AEStronglyMeasurable
    (fun V => F.innerM2 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0))
  /-- Outer volume integrand for `M₂` integrable on `s`. -/
  outerM2_int : ∀ b ∈ s, IntegrableOn (fun V => F.innerM2 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0)
  /-- Inner second-moment fiber integrand integrable at `β` for a.e. `V`. -/
  innerM2_int : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), Integrable
    (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V)

namespace DominatedRegularity

variable {V₀ β p : ℝ} {s : Set ℝ}

/-- Inner `Z_N(V, b)` is differentiable on `s` (unpacking the `dΓ` domination). -/
theorem hasDerivAt_canonicalZ (R : DominatedRegularity F V₀ β p s) (V : ℝ) (b : ℝ) (hb : b ∈ s) :
    HasDerivAt (fun b' => F.canonicalZ V b')
      (-∫ γ, F.energy V γ * Real.exp (-(b * F.energy V γ)) ∂(F.phaseMeasure V)) b := by
  have hs_b : s ∈ 𝓝 b := R.isOpen.mem_nhds hb
  have hmeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable (fun γ => Real.exp (-(b' * F.energy V γ)))
      (F.phaseMeasure V) := by
    filter_upwards [hs_b] with b' hb'
    exact R.innerZ_meas b' hb' V
  exact F.hasDerivAt_canonicalZ_of_dominated V b p hs_b (R.innerZ_int b hb V) hmeas
    (R.innerE_meas b hb V) (R.innerZ_bound V) (R.boundZ_int V)

/-- Outer `weightIntegral` is differentiable at every `b ∈ s` with derivative
    `-M₁(b, p)` (unpacking the `dV` domination). -/
theorem hasDerivAt_weightIntegral (R : DominatedRegularity F V₀ β p s) (b : ℝ) (hb : b ∈ s) :
    HasDerivAt (fun b' => F.weightIntegral b' p) (-F.firstMomentIntegral b p) b := by
  have hs_b : s ∈ 𝓝 b := R.isOpen.mem_nhds hb
  have hmeasW : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun V => F.canonicalZ V b' * Real.exp (-(b' * p * V))) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs_b] with b' hb'
    exact R.outerW_meas b' hb'
  exact (F.hasDerivAt_weightIntegral_of_dominated b p hs_b hmeasW (R.outerW_int b hb)
    (fun V b' hb' => R.hasDerivAt_canonicalZ F V b' hb')
    (fun V b' hb' => R.innerZ_int b' hb' V)
    (fun V b' hb' => R.innerE_int b' hb' V) (R.outerM1_meas b hb) R.outerW_bound R.boundW_int).2

/-- Inner `innerM1` is differentiable on `s`. -/
theorem hasDerivAt_innerM1 (R : DominatedRegularity F V₀ β p s) (V : ℝ) (b : ℝ) (hb : b ∈ s) :
    HasDerivAt (fun b' => F.innerM1 V b' p)
      (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) b := by
  have hs_b : s ∈ 𝓝 b := R.isOpen.mem_nhds hb
  have hmeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun γ => F.microEnthalpy p V γ * Real.exp (-(b' * F.energy V γ))) (F.phaseMeasure V) := by
    filter_upwards [hs_b] with b' hb'
    exact R.innerM1_meas b' hb' V
  exact F.hasDerivAt_innerM1_of_dominated V b p hs_b (R.innerM1_int b hb V) hmeas
    (R.innerHE_meas b hb V) (R.innerM1_bound V) (R.boundInnerM1_int V)

/-- Outer `firstMomentIntegral` is differentiable at `β` with derivative `-M₂(β, p)`. -/
theorem hasDerivAt_firstMomentIntegral (R : DominatedRegularity F V₀ β p s) :
    HasDerivAt (fun b => F.firstMomentIntegral b p) (-F.secondMomentIntegral β p) β := by
  have hmeasM1 : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [R.mem_nhds] with b hb
    exact R.outerM1_meas b hb
  exact (F.hasDerivAt_firstMomentIntegral_of_dominated β p R.mem_nhds hmeasM1
    (R.outerM1_int β (mem_of_mem_nhds R.mem_nhds)) R.hasDerivAt_innerM1
    (fun V b hb => R.innerZ_int b hb V)
    (fun V b hb => R.innerM1_int b hb V) (fun V b hb => R.innerHE_int b hb V)
    (R.outerM2_meas β (mem_of_mem_nhds R.mem_nhds))
    R.outerM1_bound R.boundOuterM1_int).2

/-- **Unpacking theorem for `DominatedRegularity`.**
    All conclusions of `NPT.npt_main` follow from the explicit domination fields
    of `R` and `β = 1/(kB*T)`.

    **`DominatedRegularity` 解包定理。** 由 `R` 的显式控制条件与 `β = 1/(kB*T)` 推出
    `NPT.npt_main` 的全部结论。 -/
theorem npt_main (R : DominatedRegularity F V₀ β p s) (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = inverseTemperature kB T) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β ∧
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    0 ≤ F.varEnthalpy V₀ β p ∧
    0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) ∧
    ∀ c : ℝ, 0 < c →
      F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p ∧
      F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p ∧
      F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p ∧
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T := by
  have hβs : β ∈ s := mem_of_mem_nhds R.mem_nhds
  exact NPT.npt_main F R.V₀_pos hkB hT hβ R.mem_nhds R.isOpen R.delta_pos
    R.hasDerivAt_weightIntegral R.hasDerivAt_firstMomentIntegral
    (R.outerW_int β hβs) (R.outerM1_int β hβs) (R.outerM2_int β hβs)
    (ae_of_all _ (R.innerZ_int β hβs)) (ae_of_all _ (R.innerM1_int β hβs)) R.innerM2_int

end DominatedRegularity

end FiberedNPT

end NPT
