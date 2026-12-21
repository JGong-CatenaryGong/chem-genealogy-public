import Definitions
import Proofs.Main
import Proofs.Witness

/-!
# Card-Level Statements for TH-000266 (Isothermal–Isobaric Enthalpy Response and Fluctuations)

This module collects the canonical statements corresponding directly to the
Theory Card:

* `NPT.nptDensity_normalized` — normalization of the NPT weight.
* `NPT.mean_enthalpy_eq_neg_deriv_logDelta` — `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`.
* `NPT.var_enthalpy_eq_second_deriv_logDelta` — `Var(𝓗) = ∂²β ln Δ_N |ₚ`.
* `NPT.var_enthalpy_nonneg` — `Var(𝓗) ≥ 0` and `∂²β ln Δ_N |ₚ ≥ 0`.
* `NPT.heatCapacityP_eq_var_div` — `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`.
* `NPT.general_ensemble_response` — the same cumulant identities on a general
  measure space with observables `E, V : Ω → ℝ`.
* `NPT.npt_fluctuation_response` — **primary theorem**: the bundled Theory Card
  statement under convergence, finite first/second moments, and differentiability
  under the integral sign at fixed `N, p`, together with reference-volume
  invariance.
* `NPT.npt_fluctuation_response_of_dominated` — the same conclusions with
  differentiation under the integral sign discharged from explicit local
  domination bounds (`FiberedNPT.DominatedRegularity`).
* `NPT.idealGas1D_npt_response` — exact non-vacuity witness for the 1D classical
  ideal gas (`⟨𝓗⟩ = (5/2) kB T`, `Var(𝓗) = (5/2) (kB T)² > 0`, `C_p = (5/2) kB > 0`).

本模块汇总与理论卡 TH-000266 直接对应的规范陈述：NPT 权重归一化、平均焓恒等式、
焓方差恒等式及其非负性、定压热容恒等式、一般测度空间系综响应、主定理
`NPT.npt_fluctuation_response`（含参考体积不变性）、由显式局部控制条件推出积分号下求导的
版本，以及一维经典理想气体的精确非空见证。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

variable (F : FiberedNPT)

/-- The normalized NPT weight integrates to `1` over `(0, ∞) × Γ_N(V)`.

    归一化 NPT 权重在 `(0, ∞) × Γ_N(V)` 上的积分等于 `1`。 -/
theorem nptDensity_normalized {V₀ β p : ℝ} (hV₀ : 0 < V₀)
    (hWpos : 0 < F.nptDelta V₀ β p)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0)) :
    (∫ V in Set.Ioi 0, ∫ γ, F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) = 1 := by
  have hZ : F.weightIntegral β p ≠ 0 :=
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ β p).mp hWpos)
  exact F.integral_nptDensity_eq_one (ne_of_gt hV₀) hZ hInt0

/-- Card identity 1: `⟨𝓗⟩ = -∂β ln Δ_N |ₚ` at fixed `N` and `p`.

    卡片恒等式 1：固定 `N` 和 `p` 时 `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`。 -/
theorem mean_enthalpy_eq_neg_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β :=
  npt_mean_enthalpy_eq_neg_deriv_logDelta F hV₀ hs hso hWpos h1

/-- Card identity 2: `Var(𝓗) = ∂²β ln Δ_N |ₚ` at fixed `N` and `p`.

    卡片恒等式 2：固定 `N` 和 `p` 时 `Var(𝓗) = ∂²β ln Δ_N |ₚ`。 -/
theorem var_enthalpy_eq_second_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β :=
  npt_var_enthalpy_eq_second_deriv_logDelta F hV₀ hs hso hWpos h1 h2

/-- Card inequality: `Var(𝓗) ≥ 0` and `∂²β ln Δ_N |ₚ ≥ 0`.

    卡片不等式：`Var(𝓗) ≥ 0` 且 `∂²β ln Δ_N |ₚ ≥ 0`。 -/
theorem var_enthalpy_nonneg {V₀ β p : ℝ} {s : Set ℝ}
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
      0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β :=
  npt_var_enthalpy_nonneg F hV₀ hs hso hWpos h1 h2 hInt0 hInt1 hInt2 hInner0 hInner1 hInner2

/-- Card identity 3: `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)` where `β = 1/(kB*T)`.

    卡片恒等式 3：当 `β = 1/(kB*T)` 时 `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`。 -/
theorem heatCapacityP_eq_var_div {V₀ β p kB T : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) :=
  npt_heatCapacityP_eq_var_div F hV₀ hkB hT hβ hs hso hWpos h1 h2

/-- General measure-space Boltzmann ensemble response:
    for observables `E V : Ω → ℝ` with weight `w = exp(-β * 𝓗)`, `0 < Z`, finite
    first and second moments, and differentiation under the integral sign on an
    open neighborhood of `β`, one has `⟨𝓗⟩ = -∂β ln Z`, `Var(𝓗) = ∂²β ln Z ≥ 0`.

    一般测度空间上的 Boltzmann 系综响应：对可观测 `E V : Ω → ℝ`，若 `Z > 0`、一阶与二阶矩有限，
    且在 `β` 的某开邻域内可在积分号下求导，则 `⟨𝓗⟩ = -∂β ln Z`，`Var(𝓗) = ∂²β ln Z ≥ 0`。 -/
theorem general_ensemble_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E V : Ω → ℝ} {β p : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (hso : IsOpen s) (hZpos : ∀ b ∈ s, 0 < nptZ μ E V b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => nptZ μ E V b' p) (-nptM1 μ E V b p) b)
    (h2 : HasDerivAt (fun b => nptM1 μ E V b p) (-nptM2 μ E V β p) β)
    (hInt0 : Integrable (nptWeight E V β p) μ)
    (hInt1 : Integrable (fun ω => microEnthalpy p (V ω) (E ω) * nptWeight E V β p ω) μ)
    (hInt2 : Integrable (fun ω => (microEnthalpy p (V ω) (E ω)) ^ 2 * nptWeight E V β p ω) μ) :
    nptMeanH μ E V β p = -deriv (nptLogZ μ E V p) β ∧
    nptVarH μ E V β p = deriv (deriv (nptLogZ μ E V p)) β ∧
    0 ≤ nptVarH μ E V β p := by
  have hW : ∀ b ∈ s, nptZ μ E V b p ≠ 0 := fun b hb => ne_of_gt (hZpos b hb)
  have hlog := hasDerivAt_log_partition hs hso hW h1
  have hmean : nptMeanH μ E V β p = -deriv (nptLogZ μ E V p) β := by
    unfold nptMeanH nptLogZ
    rw [hlog.deriv]
    ring
  have hsecond := hasDerivAt_deriv_log_partition (M2 := fun b => nptM2 μ E V b p) hs hso hW h1 h2
  have hvar_eq : nptVarH μ E V β p = deriv (deriv (nptLogZ μ E V p)) β := by
    unfold nptVarH nptSecondMomentH nptMeanH nptLogZ
    exact hsecond.deriv.symm
  have hw : 0 ≤ nptWeight E V β p := fun ω => (Real.exp_pos _).le
  have hnonneg := variance_nonneg_of_integrable hw (hZpos β (mem_of_mem_nhds hs)) hInt0 hInt1 hInt2
  refine ⟨hmean, hvar_eq, ?_⟩
  unfold nptVarH nptSecondMomentH nptMeanH
  exact hnonneg

/-- **Primary theorem (TH-000266).**
    For a classical `N`-particle isothermal–isobaric ensemble at fixed `N` and
    `p`, with reference volume `V₀ > 0` independent of `β` and `p`, temperature
    `T > 0`, Boltzmann constant `kB > 0`, and `β = 1/(kB*T)`, assume on an open
    neighborhood `s` of `β` that `Δ_N(b, p) > 0`, the required volume and
    phase-space integrals converge, the first and second enthalpy moments are
    finite, and differentiation under the integral sign holds with `N, p` fixed.
    Then:

    1. `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`;
    2. `Var(𝓗) = ∂²β ln Δ_N |ₚ`;
    3. `Var(𝓗) ≥ 0` and `∂²β ln Δ_N |ₚ ≥ 0`;
    4. `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`;
    5. Changing the fixed reference volume `V₀` to `c * V₀` (`c > 0`) multiplies
       `Δ_N` by `c⁻¹` and leaves `⟨𝓗⟩`, `Var(𝓗)`, and `C_p` unchanged.

    **主定理（TH-000266）。** 对于固定 `N,p` 的经典 `N` 粒子等温等压系综，参考体积 `V₀ > 0`
    不依赖于 `β,p`，`T > 0`，`kB > 0` 且 `β = 1/(kB*T)`。假设在 `β` 的某开邻域 `s` 上
    `Δ_N(b,p) > 0`，所需体积与相空间积分收敛，一阶与二阶焓矩有限，且可在固定 `N,p` 下于积分号下求导。
    则：(1) `⟨𝓗⟩ = -∂β ln Δ_N`；(2) `Var(𝓗) = ∂²β ln Δ_N`；(3) `Var(𝓗) ≥ 0` 且 `∂²β ln Δ_N ≥ 0`；
    (4) `C_p = Var(𝓗)/(kB*T²)`；(5) 将固定参考体积 `V₀` 改为 `c * V₀`（`c > 0`）仅使 `Δ_N`
    乘以 `c⁻¹`，而保持 `⟨𝓗⟩`、`Var(𝓗)` 与 `C_p` 不变。 -/
theorem npt_fluctuation_response {V₀ β p kB T : ℝ} {s : Set ℝ}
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
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T :=
  npt_main F hV₀ hkB hT hβ hs hso hWpos h1 h2 hInt0 hInt1 hInt2 hInner0 hInner1 hInner2

/-- Domination-discharged form of the primary theorem: all conclusions of
    `NPT.npt_fluctuation_response` follow from explicit local domination bounds
    `R : F.DominatedRegularity V₀ β p s`.

    主定理的控制收敛形式：由显式局部控制条件 `R : F.DominatedRegularity V₀ β p s` 推出
    `NPT.npt_fluctuation_response` 的全部结论。 -/
theorem npt_fluctuation_response_of_dominated {V₀ β p kB T : ℝ} {s : Set ℝ}
    (R : F.DominatedRegularity V₀ β p s) (hkB : 0 < kB) (hT : 0 < T)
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
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T :=
  FiberedNPT.DominatedRegularity.npt_main F R hkB hT hβ

/-- Non-vacuity witness: for the one-dimensional classical ideal gas
    (`N = 1`, mass `m > 0`, phase-space cell `h > 0`, box `[0, V]`),
    `⟨𝓗⟩ = (5/2) kB T`, `Var(𝓗) = (5/2) (kB T)² > 0`, and `C_p = (5/2) kB > 0`.

    非空见证：对于一维经典理想气体（`N = 1`，质量 `m > 0`，相空间格元 `h > 0`，盒子 `[0, V]`），
    `⟨𝓗⟩ = (5/2) kB T`，`Var(𝓗) = (5/2) (kB T)² > 0`，且 `C_p = (5/2) kB > 0`。 -/
theorem idealGas1D_npt_response {m h V₀ p kB T : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p) (hkB : 0 < kB) (hT : 0 < T) :
    (idealGas1D m h).meanEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * kB * T ∧
    (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * (kB * T) ^ 2 ∧
    0 < (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p ∧
    (idealGas1D m h).heatCapacityP kB V₀ p T = (5 / 2 : ℝ) * kB ∧
    0 < (idealGas1D m h).heatCapacityP kB V₀ p T :=
  idealGas1D_fluctuation_response_at_temperature hm hh hV₀ hp hkB hT

end NPT
