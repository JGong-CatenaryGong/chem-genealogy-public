import Statements

set_option linter.unusedVariables false

/-!
# OU — proofs
-/

namespace OU

open Filter Topology

/-! ## Elementary exponential decay building block -/

theorem tendsto_exp_neg_mul (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-(a * t))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => a * t) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have h1 : Tendsto (fun t : ℝ => Real.exp (a * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have h2 : Tendsto (fun t : ℝ => (Real.exp (a * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1
  have hfun : (fun t : ℝ => Real.exp (-(a * t))) =
      fun t : ℝ => (Real.exp (a * t))⁻¹ := by
    funext t
    rw [Real.exp_neg]
  rw [hfun]
  exact h2

theorem exp_neg_deriv (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(a * s))) (Real.exp (-(a * t)) * (-a)) t := by
  have hraw := (hasDerivAt_id t).const_mul a
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using hraw
  have h2 : HasDerivAt (fun s : ℝ => -(a * s)) (-a) t := h.neg
  exact h2.exp

/-! ## Velocity mean and its uniqueness -/

theorem mean_ode : meanOdeStatement := by
  intro v0 gamma t
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (-(gamma * s)))
      (Real.exp (-(gamma * t)) * (-gamma)) t := exp_neg_deriv gamma t
  have h4 : HasDerivAt (fun s : ℝ => v0 * Real.exp (-(gamma * s)))
      (v0 * (Real.exp (-(gamma * t)) * (-gamma))) t := h3.const_mul v0
  have hval : v0 * (Real.exp (-(gamma * t)) * (-gamma)) =
      -(gamma * meanVelocity v0 gamma t) := by
    unfold meanVelocity
    ring
  rw [← hval]
  exact h4

theorem mean_limit : meanLimitStatement := by
  intro v0 gamma hγ
  have h := tendsto_exp_neg_mul gamma hγ
  have h2 : Tendsto (fun t : ℝ => v0 * Real.exp (-(gamma * t))) atTop (𝓝 (v0 * 0)) :=
    (tendsto_const_nhds (x := v0)).mul h
  rw [show meanVelocity v0 gamma = fun t : ℝ => v0 * Real.exp (-(gamma * t)) from rfl]
  simpa using h2

theorem mean_unique : meanUniqueStatement := by
  intro v0 gamma f hf hf0 t
  set g : ℝ → ℝ := fun s => f s * Real.exp (gamma * s) with hgdef
  have hdiff_f : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hdiff_exp : Differentiable ℝ (fun s : ℝ => Real.exp (gamma * s)) := by
    intro x
    exact (((hasDerivAt_id x).const_mul gamma).exp).differentiableAt
  have hdiff : Differentiable ℝ g := by
    intro x
    exact (hdiff_f x).mul (hdiff_exp x)
  have hderiv : ∀ s, deriv g s = 0 := by
    intro s
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (gamma * s))
        (Real.exp (gamma * s) * gamma) s := by
      have h := ((hasDerivAt_id s).const_mul gamma).exp
      simpa using h
    have hgd : HasDerivAt g ((-(gamma * f s)) * Real.exp (gamma * s) +
        f s * (Real.exp (gamma * s) * gamma)) s := (hf s).mul hexp
    rw [hgd.deriv]
    ring
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv
  have hval : g t = g 0 := hconst t 0
  have hg0 : g 0 = v0 := by
    unfold g
    rw [hf0]
    simp
  have hmain : f t * Real.exp (gamma * t) = v0 := by
    rw [← hg0]
    exact hval
  unfold meanVelocity
  rw [← hmain, Real.exp_neg]
  field_simp

/-! ## Velocity variance and its uniqueness -/

theorem variance_ode : varianceOdeStatement := by
  intro sigma gamma hγ t
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (-(2 * gamma * s)))
      (Real.exp (-(2 * gamma * t)) * (-(2 * gamma))) t := exp_neg_deriv (2 * gamma) t
  have h4 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(2 * gamma * s)))
      (0 - Real.exp (-(2 * gamma * t)) * (-(2 * gamma))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h3
  have h5 : HasDerivAt (fun s : ℝ => sigma ^ 2 * (1 - Real.exp (-(2 * gamma * s))))
      (sigma ^ 2 * (0 - Real.exp (-(2 * gamma * t)) * (-(2 * gamma)))) t :=
    h4.const_mul (sigma ^ 2)
  have h6 : HasDerivAt
      (fun s : ℝ => sigma ^ 2 * (1 - Real.exp (-(2 * gamma * s))) / (2 * gamma))
      ((sigma ^ 2 * (0 - Real.exp (-(2 * gamma * t)) * (-(2 * gamma)))) / (2 * gamma)) t :=
    h5.div_const (2 * gamma)
  have hunf : velocityVariance sigma gamma =
      fun s : ℝ => sigma ^ 2 * (1 - Real.exp (-(2 * gamma * s))) / (2 * gamma) := rfl
  rw [hunf]
  convert h6 using 1
  have hγne : gamma ≠ 0 := ne_of_gt hγ
  field_simp
  ring

theorem variance_initial : varianceInitialStatement := by
  intro sigma gamma
  unfold velocityVariance
  simp

theorem variance_limit : varianceLimitStatement := by
  intro sigma gamma hγ
  have h1 := tendsto_exp_neg_mul (2 * gamma) (by linarith)
  have h2 : Tendsto
      (fun t : ℝ => sigma ^ 2 / (2 * gamma) * (1 - Real.exp (-(2 * gamma * t))))
      atTop (𝓝 (sigma ^ 2 / (2 * gamma) * (1 - 0))) :=
    (tendsto_const_nhds (x := sigma ^ 2 / (2 * gamma))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
  have hfun : velocityVariance sigma gamma =
      fun t : ℝ => sigma ^ 2 / (2 * gamma) * (1 - Real.exp (-(2 * gamma * t))) := by
    funext t
    unfold velocityVariance
    have hγne : gamma ≠ 0 := ne_of_gt hγ
    field_simp
  rw [hfun]
  have hlim : sigma ^ 2 / (2 * gamma) * (1 - 0) = stationaryVariance sigma gamma := by
    unfold stationaryVariance
    ring
  rw [hlim] at h2
  exact h2

theorem stationary_variance : stationaryVarianceStatement := by
  intro sigma gamma hγ
  unfold stationaryVariance
  have hγne : gamma ≠ 0 := ne_of_gt hγ
  field_simp
  ring

theorem stationary_preserved : stationaryPreservedStatement := by
  intro sigma gamma hγ t
  unfold varianceFromInitial velocityVariance stationaryVariance
  have hγne : gamma ≠ 0 := ne_of_gt hγ
  field_simp
  ring

theorem variance_unique : varianceUniqueStatement := by
  intro V0 sigma gamma hγ f hf hf0 t
  set s : ℝ := stationaryVariance sigma gamma with hs
  set g : ℝ → ℝ := fun u => (f u - s) * Real.exp (2 * gamma * u) with hgdef
  have hdiff_f : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hdiff_exp : Differentiable ℝ (fun u : ℝ => Real.exp (2 * gamma * u)) := by
    intro x
    exact (((hasDerivAt_id x).const_mul (2 * gamma)).exp).differentiableAt
  have hdiff : Differentiable ℝ g := by
    intro x
    exact ((hdiff_f x).sub (differentiableAt_const _)).mul (hdiff_exp x)
  have hstat0 : sigma ^ 2 - 2 * gamma * s = 0 := by
    rw [hs]
    exact stationary_variance sigma gamma hγ
  have hderiv : ∀ u, deriv g u = 0 := by
    intro u
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (2 * gamma * u))
        (Real.exp (2 * gamma * u) * (2 * gamma)) u := by
      have h := ((hasDerivAt_id u).const_mul (2 * gamma)).exp
      simpa using h
    have hgd : HasDerivAt g ((sigma ^ 2 - 2 * gamma * f u) * Real.exp (2 * gamma * u) +
        (f u - s) * (Real.exp (2 * gamma * u) * (2 * gamma))) u :=
      ((hf u).sub_const s).mul hexp
    rw [hgd.deriv]
    have hderiveq : (sigma ^ 2 - 2 * gamma * f u) * Real.exp (2 * gamma * u) +
        (f u - s) * (Real.exp (2 * gamma * u) * (2 * gamma)) =
        (sigma ^ 2 - 2 * gamma * s) * Real.exp (2 * gamma * u) := by ring
    rw [hderiveq, hstat0]
    ring
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv
  have hval : g t = g 0 := hconst t 0
  have hg0 : g 0 = V0 - s := by
    unfold g
    rw [hf0]
    simp
  have hmain : (f t - s) * Real.exp (2 * gamma * t) = V0 - s := by
    rw [← hg0]
    exact hval
  have hne : Real.exp (2 * gamma * t) ≠ 0 := Real.exp_ne_zero _
  have hstep : f t - s = (V0 - s) / Real.exp (2 * gamma * t) := by
    rw [eq_div_iff hne]
    exact hmain
  have hexp : f t = s + (V0 - s) * Real.exp (-(2 * gamma * t)) := by
    have hneg : Real.exp (-(2 * gamma * t)) = (Real.exp (2 * gamma * t))⁻¹ :=
      Real.exp_neg (2 * gamma * t)
    rw [hneg]
    have h1 : (V0 - s) * (Real.exp (2 * gamma * t))⁻¹ = f t - s := by
      rw [hstep, div_eq_mul_inv]
    linarith
  have htarget : varianceFromInitial V0 sigma gamma t =
      s + (V0 - s) * Real.exp (-(2 * gamma * t)) := by
    rw [hs]
    unfold varianceFromInitial velocityVariance stationaryVariance
    have hγne : gamma ≠ 0 := ne_of_gt hγ
    field_simp
    ring
  rw [htarget]
  exact hexp

/-! ## Mean displacement -/

theorem meanDisplacement_ode : meanDisplacementOdeStatement := by
  intro v0 gamma hγ t
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(gamma * s)))
      (Real.exp (-(gamma * t)) * (-gamma)) t := exp_neg_deriv gamma t
  have h2 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(gamma * s)))
      (0 - Real.exp (-(gamma * t)) * (-gamma)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h1
  have h3 : HasDerivAt (fun s : ℝ => v0 * (1 - Real.exp (-(gamma * s))))
      (v0 * (0 - Real.exp (-(gamma * t)) * (-gamma))) t := h2.const_mul v0
  have h4 : HasDerivAt (fun s : ℝ => v0 * (1 - Real.exp (-(gamma * s))) / gamma)
      (v0 * (0 - Real.exp (-(gamma * t)) * (-gamma)) / gamma) t := h3.div_const gamma
  have hunf : meanDisplacement v0 gamma =
      fun s : ℝ => v0 * (1 - Real.exp (-(gamma * s))) / gamma := rfl
  rw [hunf]
  have hval : v0 * (0 - Real.exp (-(gamma * t)) * (-gamma)) / gamma =
      meanVelocity v0 gamma t := by
    unfold meanVelocity
    have hγne : gamma ≠ 0 := ne_of_gt hγ
    field_simp
    ring
  rw [← hval]
  exact h4

/-! ## Long-time diffusive asymptotics -/

theorem msd_asymptotic : msdAsymptoticStatement := by
  intro v0 sigma gamma hγ
  have h1 := tendsto_exp_neg_mul gamma hγ
  have h2 := tendsto_exp_neg_mul (2 * gamma) (by linarith)
  have hfun : (fun t : ℝ =>
        meanSquaredDisplacement v0 sigma gamma t - 2 * diffusionCoeff sigma gamma * t)
      = fun t : ℝ =>
          (v0 ^ 2 / gamma ^ 2 - 3 * sigma ^ 2 / (2 * gamma ^ 3)) +
          (-2 * v0 ^ 2 / gamma ^ 2 + 2 * sigma ^ 2 / gamma ^ 3) *
              Real.exp (-(gamma * t)) +
          (v0 ^ 2 / gamma ^ 2 - sigma ^ 2 / (2 * gamma ^ 3)) *
              Real.exp (-(2 * gamma * t)) := by
    funext t
    unfold meanSquaredDisplacement meanDisplacement positionVariance diffusionCoeff
    have hγne : gamma ≠ 0 := ne_of_gt hγ
    field_simp
    have hexp2 : Real.exp (-(gamma * t * 2)) = (Real.exp (-(gamma * t))) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp2]
    ring
  rw [hfun]
  have hA : Tendsto
      (fun t : ℝ => (-2 * v0 ^ 2 / gamma ^ 2 + 2 * sigma ^ 2 / gamma ^ 3) *
        Real.exp (-(gamma * t))) atTop
      (𝓝 ((-2 * v0 ^ 2 / gamma ^ 2 + 2 * sigma ^ 2 / gamma ^ 3) * 0)) :=
    (tendsto_const_nhds (x := (-2 * v0 ^ 2 / gamma ^ 2 + 2 * sigma ^ 2 / gamma ^ 3))).mul h1
  have hB : Tendsto
      (fun t : ℝ => (v0 ^ 2 / gamma ^ 2 - sigma ^ 2 / (2 * gamma ^ 3)) *
        Real.exp (-(2 * gamma * t))) atTop
      (𝓝 ((v0 ^ 2 / gamma ^ 2 - sigma ^ 2 / (2 * gamma ^ 3)) * 0)) :=
    (tendsto_const_nhds (x := (v0 ^ 2 / gamma ^ 2 - sigma ^ 2 / (2 * gamma ^ 3)))).mul h2
  have hC := ((tendsto_const_nhds
      (x := (v0 ^ 2 / gamma ^ 2 - 3 * sigma ^ 2 / (2 * gamma ^ 3)))).add hA).add hB
  simpa using hC

theorem msd_ratio : msdRatioStatement := by
  intro v0 sigma gamma hγ
  have hasym := msd_asymptotic v0 sigma gamma hγ
  have h0 : Tendsto
      (fun t : ℝ => (meanSquaredDisplacement v0 sigma gamma t -
        2 * diffusionCoeff sigma gamma * t) / t) atTop (𝓝 0) :=
    hasym.div_atTop tendsto_id
  have hsum : Tendsto
      (fun t : ℝ => (meanSquaredDisplacement v0 sigma gamma t -
        2 * diffusionCoeff sigma gamma * t) / t + 2 * diffusionCoeff sigma gamma)
      atTop (𝓝 (0 + 2 * diffusionCoeff sigma gamma)) :=
    h0.add (tendsto_const_nhds (x := 2 * diffusionCoeff sigma gamma))
  have heq : (fun t : ℝ => meanSquaredDisplacement v0 sigma gamma t / t) =ᶠ[atTop]
      fun t : ℝ => (meanSquaredDisplacement v0 sigma gamma t -
        2 * diffusionCoeff sigma gamma * t) / t + 2 * diffusionCoeff sigma gamma := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    field_simp
    ring
  have hsum' : Tendsto
      (fun t : ℝ => (meanSquaredDisplacement v0 sigma gamma t -
        2 * diffusionCoeff sigma gamma * t) / t + 2 * diffusionCoeff sigma gamma)
      atTop (𝓝 (2 * diffusionCoeff sigma gamma)) := by
    simpa using hsum
  exact Tendsto.congr' heq.symm hsum'

/-! ## Fluctuation–dissipation -/

theorem fdt : fdtStatement := by
  intro sigma gamma kB T m hγ hm hrel
  have hγne : gamma ≠ 0 := ne_of_gt hγ
  have hmne : m ≠ 0 := ne_of_gt hm
  constructor
  · unfold stationaryVariance
    rw [hrel]
    field_simp
  · unfold diffusionCoeff
    rw [hrel]
    field_simp

/-- Composite result. -/
theorem Result : ResultStatement :=
  ⟨mean_ode, variance_ode, variance_initial, mean_limit, variance_limit,
   stationary_variance, stationary_preserved, mean_unique, variance_unique,
   meanDisplacement_ode, msd_asymptotic, msd_ratio, fdt⟩

/-- Concrete witness: `σ = 2`, `γ = 1`, `v₀ = 1`, `t = 1`. -/
theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold meanVelocity
    norm_num
  · unfold stationaryVariance
    norm_num
  · unfold diffusionCoeff
    norm_num
  · norm_num
  · unfold varianceFromInitial velocityVariance stationaryVariance
    norm_num
    ring

end OU
