/-
  Proofs for the relation between TH-000188 (Cottrell potential-step diffusion
  current) and TH-000201 (Nernst–Planck electrodiffusion and current
  conservation).

  The main lemmas compute the Nernst–Planck objects of the bridged system
  (`cottrellSystem M τ₀ hτ₀`) in terms of the Cottrell one-dimensional profile:

  * `speciesFlux_cottrellSystem`: the species flux is purely diffusive; the
    migration component vanishes because the potential is constant;
  * `divergence_speciesFlux_cottrellSystem`: the divergence of the species flux
    is `-D ∂ₓₓ c` of the one-dimensional profile;
  * `profile_heat_equation_all`: the heat equation holds for the Cottrell profile
    at every real spatial point (the left theorem is stated for `x ≥ 0`);
  * `cottrell_balance`: the Nernst–Planck species balance at the Cottrell profile
    on the physical time window `τ₀ < t`;
  * `current_eq_currentDensity`: the Cottrell current `n F A D ∂ₓc` equals
    `n A` times the magnitude of the Nernst–Planck current density at the
    electrode surface `x = 0`;
  * `charge_balance`: the local charge balance of the right theory holds at the
    Cottrell profile on the window;
  * `surface_flux_neg`: the surface flux is strictly negative, so the Cottrell
    profile is not a zero-flux Boltzmann state of the right theory;
  * `naive_identification_refuted`: the Cottrell profile cannot be the
    concentration field of a Nernst–Planck system at all times (the short-time
    behaviour is not spatially differentiable at `t = 0`).
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Definitions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace ChemRelation

open COTTRELL NPFLUX Filter MeasureTheory
open scoped Topology

noncomputable section

/-! ## Nernst–Planck species flux of the bridged system -/

lemma speciesFlux_cottrellSystem (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    (x : NPFLUX.Point) (t : ℝ) (k : Fin 3) :
    NPFLUX.speciesFlux (cottrellSystem M τ0 hτ0) () x t k =
      -M.D * (if k = 0 then deriv (fun ξ : ℝ => M.profile ξ (cottrellTime τ0 t)) (x 0) else 0) := by
  rw [NPFLUX.speciesFlux_apply]
  have hpot : NPFLUX.coordDeriv k (cottrellSystem M τ0 hτ0).potential x = 0 := by
    change NPFLUX.coordDeriv k (fun _ : NPFLUX.Point => (0 : ℝ)) x = 0
    exact NPFLUX.coordDeriv_const k 0 x
  rw [hpot]
  have hconc : (fun y : NPFLUX.Point => (cottrellSystem M τ0 hτ0).concentration () y t)
      = fun y : NPFLUX.Point => M.profile (y 0) (cottrellTime τ0 t) := rfl
  rw [hconc, profile_lift_coordDeriv M (cottrellTime τ0 t) (cottrellTime_pos hτ0 t) k x]
  simp [cottrellSystem]

/-- Divergence of a field whose only nonzero component is the `0`-component
`A (y)`: it is the coordinate derivative of `A` along `e₀`. -/
lemma divergence_axis0 (A : NPFLUX.Point → ℝ) (x : NPFLUX.Point) :
    NPFLUX.divergence (fun y : NPFLUX.Point => fun k : Fin 3 => if k = 0 then A y else 0) x =
      NPFLUX.coordDeriv 0 A x := by
  unfold NPFLUX.divergence NPFLUX.coordDeriv
  rw [Fin.sum_univ_three]
  have h0 : fderiv ℝ (fun y : NPFLUX.Point => if (0 : Fin 3) = 0 then A y else (0 : ℝ)) x
      (NPFLUX.axis 0) = fderiv ℝ A x (NPFLUX.axis 0) := by
    have hfun : (fun y : NPFLUX.Point => if (0 : Fin 3) = 0 then A y else (0 : ℝ)) = A := by
      funext y; simp
    rw [hfun]
  have h1 : fderiv ℝ (fun y : NPFLUX.Point => if (1 : Fin 3) = 0 then A y else (0 : ℝ)) x
      (NPFLUX.axis 1) = 0 := by
    have hfun : (fun y : NPFLUX.Point => if (1 : Fin 3) = 0 then A y else (0 : ℝ)) =
        fun _ => (0 : ℝ) := by
      funext y; norm_num
    rw [hfun]
    simp
  have h2 : fderiv ℝ (fun y : NPFLUX.Point => if (2 : Fin 3) = 0 then A y else (0 : ℝ)) x
      (NPFLUX.axis 2) = 0 := by
    have hfun : (fun y : NPFLUX.Point => if (2 : Fin 3) = 0 then A y else (0 : ℝ)) =
        fun _ => (0 : ℝ) := by
      funext y; norm_num
    rw [hfun]
    simp
  rw [h0, h1, h2]
  simp

lemma divergence_speciesFlux_cottrellSystem (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    (x : NPFLUX.Point) (t : ℝ) :
    NPFLUX.divergence (fun y : NPFLUX.Point =>
        NPFLUX.speciesFlux (cottrellSystem M τ0 hτ0) () y t) x =
      -M.D * deriv (fun ξ : ℝ =>
        deriv (fun η : ℝ => M.profile η (cottrellTime τ0 t)) ξ) (x 0) := by
  have hfield : (fun y : NPFLUX.Point => NPFLUX.speciesFlux (cottrellSystem M τ0 hτ0) () y t)
      = fun y : NPFLUX.Point => fun k : Fin 3 =>
          if k = 0 then (-M.D * deriv (fun ξ : ℝ => M.profile ξ (cottrellTime τ0 t)) (y 0))
          else 0 := by
    funext y k
    rw [speciesFlux_cottrellSystem M τ0 hτ0 y t k]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  rw [hfield, divergence_axis0
    (fun y : NPFLUX.Point => -M.D * deriv (fun ξ : ℝ => M.profile ξ (cottrellTime τ0 t)) (y 0)) x]
  have hxx := COTTRELL.hasDerivAt_profile_xx M (cottrellTime_pos hτ0 t) (x 0)
  have hg := hxx.const_mul (-M.D)
  rw [← hxx.deriv] at hg
  have key := coordDeriv_lift (k := (0 : Fin 3)) hg
  simpa using key

/-! ## Heat equation and the Nernst–Planck species balance -/

/-- The heat equation for the Cottrell similarity profile at every real spatial
point `x` (the left interface proves it for `x ≥ 0`; the proof uses no sign
restriction). -/
lemma profile_heat_equation_all (M : COTTRELL.CottrellModel) {x t : ℝ} (ht : 0 < t) :
    deriv (fun τ : ℝ => M.profile x τ) t =
      M.D * deriv (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η t) ξ) x := by
  rw [(COTTRELL.hasDerivAt_profile_t M ht x).deriv]
  rw [show deriv (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η t) ξ) x =
      (-(M.cb * M.diffusionArgument x t / (Real.sqrt Real.pi * M.D * t)) *
        Real.exp (-(M.diffusionArgument x t) ^ 2)) from
    (COTTRELL.hasDerivAt_profile_xx M ht x).deriv]
  have hD : 0 < M.D := M.D_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hD.ne', ht.ne', hsqrt_pi]

/-- The Nernst–Planck species balance holds at the Cottrell profile for every
point and every time on the physical window `τ₀ < t`. -/
lemma cottrell_balance (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    (x : NPFLUX.Point) {t : ℝ} (ht : τ0 < t) :
    deriv (fun s : ℝ => (cottrellSystem M τ0 hτ0).concentration () x s) t +
      NPFLUX.divergence (fun y : NPFLUX.Point =>
        NPFLUX.speciesFlux (cottrellSystem M τ0 hτ0) () y t) x = 0 := by
  have ht0 : 0 < t := lt_trans hτ0 ht
  have hEq : (fun s : ℝ => (cottrellSystem M τ0 hτ0).concentration () x s)
      =ᶠ[nhds t] fun s : ℝ => M.profile (x 0) s := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    change M.profile (x 0) (cottrellTime τ0 s) = M.profile (x 0) s
    rw [cottrellTime_of_ge hτ0 (le_of_lt hs)]
  have hder' : deriv (fun s : ℝ => (cottrellSystem M τ0 hτ0).concentration () x s) t
      = deriv (fun s : ℝ => M.profile (x 0) s) t := by
    have hP := (COTTRELL.hasDerivAt_profile_t M ht0 (x 0)).congr_of_eventuallyEq hEq
    rw [hP.deriv, (COTTRELL.hasDerivAt_profile_t M ht0 (x 0)).deriv]
  rw [hder', divergence_speciesFlux_cottrellSystem M τ0 hτ0 x t,
    cottrellTime_of_ge hτ0 (le_of_lt ht), profile_heat_equation_all M ht0]
  ring

/-! ## Current density dictionary and the Cottrell current -/

lemma currentDensity_cottrellSystem (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    (x : NPFLUX.Point) (t : ℝ) (k : Fin 3) :
    NPFLUX.currentDensity (cottrellSystem M τ0 hτ0) x t k =
      M.constants.F * NPFLUX.speciesFlux (cottrellSystem M τ0 hτ0) () x t k := by
  unfold NPFLUX.currentDensity
  simp [cottrellSystem]

/-- On the physical window the Cottrell faradaic current equals `n A` times the
magnitude of the Nernst–Planck current density at the electrode surface. -/
lemma current_eq_currentDensity (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    {τ : ℝ} (hτ : τ0 < τ) :
    M.current τ =
      M.n * M.A * (-(NPFLUX.currentDensity (cottrellSystem M τ0 hτ0) (0 : NPFLUX.Point) τ 0)) := by
  have htime : cottrellTime τ0 τ = τ := cottrellTime_of_ge hτ0 (le_of_lt hτ)
  rw [currentDensity_cottrellSystem M τ0 hτ0 (0 : NPFLUX.Point) τ 0,
    speciesFlux_cottrellSystem M τ0 hτ0 (0 : NPFLUX.Point) τ 0, htime]
  simp only [ite_true]
  change M.current τ = M.n * M.A * (-(M.constants.F * (-M.D * M.surfaceGradient τ)))
  simp [COTTRELL.CottrellModel.current, COTTRELL.CottrellModel.diffusionFlux]
  ring

/-- The electrode surface flux is strictly negative: the Cottrell profile is
driven by the absorbing boundary condition `c(0,t) = 0`, not by a vanishing
flux, so it lies outside the zero-flux (Boltzmann) branch of the right theory. -/
lemma surface_flux_neg (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    {τ : ℝ} (hτ : τ0 < τ) :
    NPFLUX.speciesFlux (cottrellSystem M τ0 hτ0) () (0 : NPFLUX.Point) τ 0 < 0 := by
  have hτpos : 0 < τ := lt_trans hτ0 hτ
  have htime : cottrellTime τ0 τ = τ := cottrellTime_of_ge hτ0 (le_of_lt hτ)
  rw [speciesFlux_cottrellSystem M τ0 hτ0 (0 : NPFLUX.Point) τ 0, htime]
  simp only [ite_true]
  change -M.D * M.surfaceGradient τ < 0
  rw [COTTRELL.surface_gradient_formula M hτpos]
  have hD : 0 < M.D := M.D_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcb : 0 < M.cb := M.cb_pos
  have hsqrt : 0 < Real.sqrt (Real.pi * M.D * τ) := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < M.D * (M.cb / Real.sqrt (Real.pi * M.D * τ)) := by positivity
  linarith

/-! ## Local charge balance -/

/-- The local charge balance of the right theory holds at the Cottrell profile on
the physical window.  This is the right theory's `chargeDensity_deriv` and
`currentDensity_divergence` combined with `cottrell_balance`. -/
lemma charge_balance (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    (x : NPFLUX.Point) {τ : ℝ} (hτ : τ0 < τ) :
    deriv (fun s : ℝ => NPFLUX.chargeDensity (cottrellSystem M τ0 hτ0) x s) τ +
      NPFLUX.divergence (fun y : NPFLUX.Point =>
        NPFLUX.currentDensity (cottrellSystem M τ0 hτ0) y τ) x = 0 := by
  set S := cottrellSystem M τ0 hτ0
  rw [NPFLUX.chargeDensity_deriv, NPFLUX.currentDensity_divergence]
  have h1 : (∑ i : Unit, (S.z i : ℝ) * deriv (fun s : ℝ => S.concentration i x s) τ) =
      deriv (fun s : ℝ => S.concentration () x s) τ := by
    simp [S, cottrellSystem]
  have h2 : (∑ i : Unit, (S.z i : ℝ) *
        NPFLUX.divergence (fun y : NPFLUX.Point => NPFLUX.speciesFlux S i y τ) x) =
      NPFLUX.divergence (fun y : NPFLUX.Point => NPFLUX.speciesFlux S () y τ) x := by
    simp [S, cottrellSystem]
  rw [h1, h2]
  have hbal := cottrell_balance M τ0 hτ0 x hτ
  have hF : S.constants.F = M.constants.F := rfl
  change M.constants.F * deriv (fun s : ℝ => S.concentration () x s) τ +
      M.constants.F * NPFLUX.divergence (fun y : NPFLUX.Point =>
        NPFLUX.speciesFlux S () y τ) x = 0
  rw [← mul_add, hbal, mul_zero]

/-! ## Bridge package -/

lemma bridgePackage (M : COTTRELL.CottrellModel) (τ0 τ : ℝ) (hτ0 : 0 < τ0) (h : τ0 < τ) :
    BridgePackage M τ0 τ hτ0 := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · rfl
  · intro x
    rfl
  · intro i x s
    rfl
  · intro x s hs
    change M.profile (x 0) (cottrellTime τ0 s) = M.profile (x 0) s
    rw [cottrellTime_of_ge hτ0 hs]
  · intro x s hs
    exact cottrellTime_of_ge hτ0 hs

/-! ## Exclusion: the naive global identification is impossible -/

/-- The Cottrell profile cannot be the concentration field of a Nernst–Planck
system at *all* times: at `t = 0` the left profile is the indicator-type function
`x₀ ↦ (if x₀ = 0 then 0 else c_b)`, which is discontinuous at the origin, while
the right structure requires spatial differentiability at every time.  Hence a
literal model equivalence with `τ = t` is refuted; only the positive-time window
bridge above is consistent with the right regularity fields. -/
lemma naive_identification_refuted (M : COTTRELL.CottrellModel)
    (S : NPFLUX.NernstPlanckSystem Unit)
    (h : ∀ (x : NPFLUX.Point) (t : ℝ), S.concentration () x t = M.profile (x 0) t) : False := by
  have hdiff : DifferentiableAt ℝ
      (fun y : NPFLUX.Point => S.concentration () y 0) (0 : NPFLUX.Point) :=
    S.space_differentiable () 0 0
  have hcont : ContinuousAt (fun y : NPFLUX.Point => M.profile (y 0) 0) (0 : NPFLUX.Point) := by
    have hEq : (fun y : NPFLUX.Point => S.concentration () y 0) =
        fun y : NPFLUX.Point => M.profile (y 0) 0 := by
      funext y
      exact h y 0
    rw [← hEq]
    exact hdiff.continuousAt
  let y : ℕ → NPFLUX.Point := fun n k => if k = 0 then 1 / ((n : ℝ) + 1) else 0
  have hy : Tendsto y atTop (𝓝 (0 : NPFLUX.Point)) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases hk : k = 0
    · have hseq := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [y, hk] using hseq
    · simp [y, hk]
  have hyval : ∀ n, M.profile (y n 0) 0 = M.cb := by
    intro n
    have hpos : 0 < y n 0 := by
      have hyv : y n 0 = 1 / ((n : ℝ) + 1) := by simp [y]
      rw [hyv]
      positivity
    simp [COTTRELL.CottrellModel.profile, ne_of_gt hpos]
  have hcomp : Tendsto (fun n => M.profile (y n 0) 0) atTop (𝓝 0) := by
    have hc := hcont.tendsto.comp hy
    have h0 : M.profile (0 : ℝ) 0 = 0 := by
      simp [COTTRELL.CottrellModel.profile]
    simpa [Function.comp_def, h0] using hc
  have hconst : Tendsto (fun n => M.profile (y n 0) 0) atTop (𝓝 M.cb) := by
    have : (fun n => M.profile (y n 0) 0) = fun _ => M.cb := by
      funext n
      exact hyval n
    rw [this]
    exact tendsto_const_nhds
  have heq : M.cb = 0 := tendsto_nhds_unique hconst hcomp
  exact (ne_of_gt M.cb_pos) heq

/-! ## Window integral of the accumulated faradaic charge -/

/-- On the physical window `(τ₀, τ]` the increment of the accumulated faradaic
charge of the left theory equals `n A` times the time integral of the negative
Nernst–Planck surface current density.  This is the integral form of the pointwise
current dictionary `ChemRelation.current_eq_currentDensity`. -/
lemma charge_window (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0) {τ : ℝ}
    (hτ : τ0 < τ) :
    M.charge τ - M.charge τ0 =
      M.n * M.A * ∫ s in τ0..τ,
        (-(NPFLUX.currentDensity (cottrellSystem M τ0 hτ0) (0 : NPFLUX.Point) s 0)) := by
  have hint0 : IntervalIntegrable (fun s : ℝ => M.current s) volume 0 τ0 := by
    have hbase : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 τ0 := by
      apply intervalIntegral.intervalIntegrable_rpow'
      norm_num
    have hmul := hbase.const_mul M.constantK
    refine hmul.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Set.uIoc_of_le hτ0.le] at hs
    rw [COTTRELL.current_eq_constantK_mul_rpow M hs.1]
  have hint1 : IntervalIntegrable (fun s : ℝ => M.current s) volume τ0 τ := by
    have hbase : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume τ0 τ := by
      apply intervalIntegral.intervalIntegrable_rpow'
      norm_num
    have hmul := hbase.const_mul M.constantK
    refine hmul.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Set.uIoc_of_le (le_of_lt hτ)] at hs
    rw [COTTRELL.current_eq_constantK_mul_rpow M (lt_trans hτ0 hs.1)]
  have hsplit : M.charge τ - M.charge τ0 = ∫ s in τ0..τ, M.current s := by
    unfold COTTRELL.CottrellModel.charge
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s : ℝ => M.current s) (μ := volume) hint0 hint1
    rw [← hadd]
    ring
  calc M.charge τ - M.charge τ0 = ∫ s in τ0..τ, M.current s := hsplit
    _ = ∫ s in τ0..τ, M.n * M.A *
          (-(NPFLUX.currentDensity (cottrellSystem M τ0 hτ0) (0 : NPFLUX.Point) s 0)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (le_of_lt hτ)
        intro s hs
        exact current_eq_currentDensity M τ0 hτ0 hs.1
    _ = M.n * M.A * ∫ s in τ0..τ,
          (-(NPFLUX.currentDensity (cottrellSystem M τ0 hτ0) (0 : NPFLUX.Point) s 0)) := by
        rw [intervalIntegral.integral_const_mul]

end

end ChemRelation
