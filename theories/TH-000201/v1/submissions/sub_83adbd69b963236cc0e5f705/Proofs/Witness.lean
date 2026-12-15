/-
  Concrete non-vacuity and non-triviality witnesses for TH-000201 (NPFLUX).

  * `zeroFluxSystem` has linear potential `φ(x) = x₀` and Boltzmann profile
    `c(x,t) = 2 exp(-x₀)`. Its Nernst–Planck flux vanishes identically, while
    the concentration and potential are spatially non-constant.
  * `transportSystem` has `c(x,t) = 1 + t²`, `R = 2t`, and nonzero flux/current,
    witnessing that the flux balance and charge-current balance are non-vacuous.
  * `constantSystem` has constant positive concentration `2`, zero potential,
    zero production and zero flux, witnessing positive conserved box amounts.
-/

import Statements
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace NPFLUX

def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Linear coordinate projection `x ↦ x₀`. -/
noncomputable def coord0Map : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (0 : Fin 3)

noncomputable def witnessPotential (x : Point) : ℝ := coord0Map x

lemma witnessPotential_fderiv (x : Point) :
    fderiv ℝ witnessPotential x = coord0Map := by
  unfold witnessPotential
  exact coord0Map.fderiv

lemma coord0Map_axis (k : Fin 3) :
    coord0Map (axis k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [coord0Map, axis]
  · have h0k : (0 : Fin 3) ≠ k := fun h => hk h.symm
    simp [coord0Map, axis, hk, h0k]

lemma witnessPotential_coordDeriv (k : Fin 3) (x : Point) :
    coordDeriv k witnessPotential x = if k = 0 then (1 : ℝ) else 0 := by
  unfold coordDeriv
  rw [witnessPotential_fderiv]
  exact coord0Map_axis k

lemma witnessPotential_differentiable (x : Point) :
    DifferentiableAt ℝ witnessPotential x := by
  unfold witnessPotential
  exact coord0Map.differentiableAt

lemma witnessPotential_twice_differentiable (k : Fin 3) (x : Point) :
    DifferentiableAt ℝ (fun y => coordDeriv k witnessPotential y) x := by
  have hfun : (fun y : Point => coordDeriv k witnessPotential y) =
      fun _ => if k = 0 then (1 : ℝ) else 0 := by
    funext y
    exact witnessPotential_coordDeriv k y
  rw [hfun]
  exact differentiableAt_const _

lemma witnessPotential_contDiff : ContDiff ℝ 2 witnessPotential := by
  unfold witnessPotential
  exact coord0Map.contDiff

/-- Boltzmann witness profile `c(x) = 2 exp(-x₀)`. -/
noncomputable def witnessExp (x : Point) : ℝ :=
  2 * Real.exp (-x 0)

lemma witnessExp_pos (x : Point) : 0 < witnessExp x := by
  unfold witnessExp
  positivity

lemma witnessExp_contDiff : ContDiff ℝ 2 witnessExp := by
  have hlin : ContDiff ℝ 2 (fun y : Point => -(y 0)) := by
    have h : ContDiff ℝ 2 (fun y : Point => coord0Map y) := coord0Map.contDiff
    have hneg := h.neg
    simpa [coord0Map] using hneg
  have hexp : ContDiff ℝ 2 (fun y : Point => Real.exp (-(y 0))) :=
    Real.contDiff_exp.comp hlin
  have h2 : ContDiff ℝ 2 (fun y : Point => (2 : ℝ) * Real.exp (-(y 0))) := by
    have hsmul := hexp.const_smul (2 : ℝ)
    simpa [smul_eq_mul] using hsmul
  change ContDiff ℝ 2 (fun y : Point => 2 * Real.exp (-(y 0)))
  exact h2

lemma witnessExp_hasFDerivAt (x : Point) :
    HasFDerivAt witnessExp ((-witnessExp x) • coord0Map) x := by
  have hlin : HasFDerivAt (fun y : Point => -(coord0Map y)) (-coord0Map) x :=
    (coord0Map.hasFDerivAt (x := x)).neg
  have hexp : HasFDerivAt (fun y : Point => Real.exp (-(coord0Map y)))
      (Real.exp (-(coord0Map x)) • (-coord0Map)) x := hlin.exp
  have hmul : HasFDerivAt (fun y : Point => 2 * Real.exp (-(coord0Map y)))
      ((2 : ℝ) • (Real.exp (-(coord0Map x)) • (-coord0Map))) x :=
    hexp.const_mul (2 : ℝ)
  convert hmul using 1
  · ext y
    simp [witnessExp, coord0Map]
  · ext v
    simp only [smul_apply, neg_apply, smul_eq_mul]
    simp [witnessExp, coord0Map]
    ring

lemma witnessExp_coordDeriv (k : Fin 3) (x : Point) :
    coordDeriv k witnessExp x = if k = 0 then -witnessExp x else 0 := by
  unfold coordDeriv
  rw [(witnessExp_hasFDerivAt x).fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [coord0Map_axis k]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

lemma coordDeriv_const (k : Fin 3) (c : ℝ) (x : Point) :
    coordDeriv k (fun _ : Point => c) x = 0 := by
  unfold coordDeriv
  simp [fderiv_const]

/-- Zero-flux Boltzmann system with one species, `D = 1`, `z = 1`,
    `φ(x) = x₀`, `c(x,t) = 2 exp(-x₀)`, and zero production. -/
noncomputable def zeroFluxSystem : NernstPlanckSystem Unit where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  D := fun _ => 1
  D_pos := by intro i; norm_num
  z := fun _ => 1
  potential := witnessPotential
  concentration := fun _ x _ => witnessExp x
  production := fun _ _ _ => 0
  potential_differentiable := witnessPotential_differentiable
  potential_twice_differentiable := witnessPotential_twice_differentiable
  time_differentiable := by
    intro i x t
    exact differentiableAt_const _
  space_differentiable := by
    intro i t x
    exact (witnessExp_contDiff.differentiable (by norm_num)) x
  space_twice_differentiable := by
    intro i t k x
    change DifferentiableAt ℝ
      (fun y : Point => coordDeriv k (fun z : Point => witnessExp z) y) x
    have hEq : (fun y : Point => coordDeriv k (fun z : Point => witnessExp z) y) =
        fun y => if k = 0 then -witnessExp y else 0 := by
      funext y
      change coordDeriv k witnessExp y = (if k = 0 then -witnessExp y else 0)
      exact witnessExp_coordDeriv k y
    rw [hEq]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact ((witnessExp_contDiff.differentiable (by norm_num)) x).neg
    · simp only [hk, ↓reduceIte]
      exact differentiableAt_const _

lemma zeroFluxSystem_flux_zero (x : Point) (t : ℝ) :
    speciesFlux zeroFluxSystem () x t = 0 := by
  funext k
  rw [speciesFlux_apply]
  simp only [zeroFluxSystem, migrationCoefficient, electrochemicalCoefficient,
    witnessConstants, witnessExp_coordDeriv, witnessPotential_coordDeriv]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

lemma zeroFluxSystem_balance : SatisfiesSpeciesBalance zeroFluxSystem := by
  intro i x t
  have hder : deriv (fun s : ℝ => witnessExp x) t = 0 :=
    deriv_const t (witnessExp x)
  have hflux : (fun y : Point => speciesFlux zeroFluxSystem i y t) =
      fun _ => 0 := by
    funext y
    exact zeroFluxSystem_flux_zero y t
  have hdiv : divergence (fun y : Point => speciesFlux zeroFluxSystem i y t) x = 0 := by
    rw [hflux]
    unfold divergence
    simp
  have hprod : zeroFluxSystem.production i x t = 0 := rfl
  change deriv (fun s : ℝ => witnessExp x) t +
    divergence (fun y : Point => speciesFlux zeroFluxSystem i y t) x = 0
  rw [hder, hdiv]
  simp

lemma zeroFluxSystem_profile (x : Point) :
    witnessExp x =
      boltzmannProfile zeroFluxSystem () (witnessExp 0) (witnessPotential 0) x := by
  unfold boltzmannProfile
  simp only [zeroFluxSystem, electrochemicalCoefficient, witnessConstants,
    witnessPotential, coord0Map, witnessExp]
  simp

lemma witness_zeroFlux_nonconstant :
    witnessExp (0 : Point) ≠ witnessExp (axis 0) := by
  have h0 : witnessExp (0 : Point) = 2 := by
    simp [witnessExp]
  have h1 : witnessExp (axis 0) = 2 * Real.exp (-1) := by
    simp [witnessExp, axis]
  intro h
  rw [h0, h1] at h
  have hexp : Real.exp (-1 : ℝ) = 1 := by
    have h2 : (2 : ℝ) * Real.exp (-1) = 2 * 1 := by simpa using h
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h2
  have hlt : Real.exp (-1 : ℝ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

lemma zeroFluxSystem_joint_smooth :
    ContDiff ℝ 1 (fun p : ℝ × Point => witnessExp p.2) := by
  have h1 : ContDiff ℝ 1 (fun x : Point => witnessExp x) :=
    witnessExp_contDiff.of_le (by norm_num)
  exact h1.comp contDiff_snd

noncomputable def zeroFluxSmooth : SmoothNernstPlanckSystem Unit where
  system := zeroFluxSystem
  potential_smooth := witnessPotential_contDiff
  space_smooth := by
    intro i t
    simpa [zeroFluxSystem] using witnessExp_contDiff
  concentration_joint_smooth := by
    intro i
    simpa [zeroFluxSystem] using zeroFluxSystem_joint_smooth
  production_joint_smooth := by
    intro i
    simpa [zeroFluxSystem] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ × Point => (0 : ℝ)))

theorem witness_zeroFlux_bundle :
    (∀ x, speciesFlux zeroFluxSystem () x 0 = 0) ∧
    (∀ x, witnessExp x =
      boltzmannProfile zeroFluxSystem () (witnessExp 0) (witnessPotential 0) x) ∧
    witnessExp (0 : Point) ≠ witnessExp (axis 0) := by
  refine ⟨fun x => zeroFluxSystem_flux_zero x 0, zeroFluxSystem_profile, ?_⟩
  exact witness_zeroFlux_nonconstant

/-! ## Nonzero transport/current witness -/

noncomputable def transportConcentration (_x : Point) (t : ℝ) : ℝ :=
  1 + t ^ 2

noncomputable def transportProduction (_x : Point) (t : ℝ) : ℝ :=
  2 * t

lemma transportConcentration_hasDerivAt (x : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => transportConcentration x s) (2 * t) t := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    norm_num
  have h := hpow.const_add 1
  simpa [transportConcentration] using h

lemma transportConcentration_differentiable_time (x : Point) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => transportConcentration x s) t :=
  (transportConcentration_hasDerivAt x t).differentiableAt

lemma transportConcentration_coordDeriv (k : Fin 3) (t : ℝ) (x : Point) :
    coordDeriv k (fun y : Point => transportConcentration y t) x = 0 := by
  have hfun : (fun y : Point => transportConcentration y t) =
      fun _ : Point => 1 + t ^ 2 := by
    funext y
    rfl
  rw [hfun]
  exact coordDeriv_const k (1 + t ^ 2) x

noncomputable def transportSystem : NernstPlanckSystem Unit where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  D := fun _ => 1
  D_pos := by intro i; norm_num
  z := fun _ => 1
  potential := witnessPotential
  concentration := fun _ x t => transportConcentration x t
  production := fun _ x t => transportProduction x t
  potential_differentiable := witnessPotential_differentiable
  potential_twice_differentiable := witnessPotential_twice_differentiable
  time_differentiable := by
    intro i x t
    exact transportConcentration_differentiable_time x t
  space_differentiable := by
    intro i t x
    have hfun : (fun y : Point => transportConcentration y t) =
        fun _ : Point => 1 + t ^ 2 := by
      funext y
      rfl
    rw [hfun]
    exact differentiableAt_const _
  space_twice_differentiable := by
    intro i t k x
    have hfun : (fun y : Point =>
        coordDeriv k (fun z => transportConcentration z t) y) =
        fun _ : Point => 0 := by
      funext y
      exact transportConcentration_coordDeriv k t y
    rw [hfun]
    exact differentiableAt_const _

lemma transportFlux_component (k : Fin 3) (x : Point) (t : ℝ) :
    speciesFlux transportSystem () x t k =
      if k = 0 then -(1 + t ^ 2) else 0 := by
  rw [speciesFlux_apply]
  simp only [transportSystem, migrationCoefficient, electrochemicalCoefficient,
    witnessConstants, witnessPotential_coordDeriv]
  have hdc : coordDeriv k (fun y : Point => transportConcentration y t) x = 0 :=
    transportConcentration_coordDeriv k t x
  rw [hdc]
  by_cases hk : k = 0
  · simp [hk, transportConcentration]
  · simp [hk]

lemma transportFlux_eq_const (t : ℝ) :
    (fun y : Point => speciesFlux transportSystem () y t) =
      fun _ => fun k : Fin 3 => if k = 0 then -(1 + t ^ 2) else 0 := by
  funext y k
  exact transportFlux_component k y t

lemma transportSystem_balance : SatisfiesSpeciesBalance transportSystem := by
  intro i x t
  have hder : deriv (fun s : ℝ => transportConcentration x s) t = 2 * t :=
    (transportConcentration_hasDerivAt x t).deriv
  have hflux : (fun y : Point => speciesFlux transportSystem i y t) =
      fun _ => fun k : Fin 3 => if k = 0 then -(1 + t ^ 2) else 0 := by
    funext y k
    exact transportFlux_component k y t
  have hdiv : divergence (fun y : Point => speciesFlux transportSystem i y t) x = 0 := by
    rw [hflux]
    unfold divergence
    simp
  have hprod : transportSystem.production i x t = 2 * t := rfl
  change deriv (fun s : ℝ => transportConcentration x s) t +
    divergence (fun y : Point => speciesFlux transportSystem i y t) x = 2 * t
  rw [hder, hdiv]
  ring

lemma transport_current_nonzero :
    ∃ (x : Point) (t : ℝ) (k : Fin 3),
      currentDensity transportSystem x t k ≠ 0 := by
  refine ⟨0, 0, 0, ?_⟩
  have hflux : speciesFlux transportSystem () (0 : Point) 0 0 = -1 := by
    rw [transportFlux_component]
    norm_num
  have hcurrent : currentDensity transportSystem (0 : Point) 0 0 =
      speciesFlux transportSystem () (0 : Point) 0 0 := by
    unfold currentDensity
    simp [transportSystem, witnessConstants]
  change currentDensity transportSystem (0 : Point) 0 0 ≠ 0
  rw [hcurrent, hflux]
  norm_num

theorem witness_transport_bundle :
    (∀ x t, deriv (fun s => transportSystem.concentration () x s) t +
      divergence (fun y => speciesFlux transportSystem () y t) x =
        transportSystem.production () x t) ∧
    (∃ (x : Point) (t : ℝ) (k : Fin 3),
      currentDensity transportSystem x t k ≠ 0) := by
  refine ⟨fun x t => transportSystem_balance () x t, ?_⟩
  exact transport_current_nonzero

/-! ## Positive conserved box amount witness -/

noncomputable def zeroPotential (x : Point) : ℝ := 0

lemma zeroPotential_coordDeriv (k : Fin 3) (x : Point) :
    coordDeriv k zeroPotential x = 0 := by
  change coordDeriv k (fun _ : Point => (0 : ℝ)) x = 0
  exact coordDeriv_const k 0 x

noncomputable def constantSystem : NernstPlanckSystem Unit where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  D := fun _ => 1
  D_pos := by intro i; norm_num
  z := fun _ => 1
  potential := zeroPotential
  concentration := fun _ _ _ => 2
  production := fun _ _ _ => 0
  potential_differentiable := by
    intro x
    change DifferentiableAt ℝ (fun _ : Point => (0 : ℝ)) x
    exact differentiableAt_const _
  potential_twice_differentiable := by
    intro k x
    have hfun : (fun y : Point => coordDeriv k zeroPotential y) =
        fun _ => (0 : ℝ) := by
      funext y
      exact zeroPotential_coordDeriv k y
    rw [hfun]
    exact differentiableAt_const _
  time_differentiable := by
    intro i x t
    change DifferentiableAt ℝ (fun _ : ℝ => (2 : ℝ)) t
    exact differentiableAt_const _
  space_differentiable := by
    intro i t x
    change DifferentiableAt ℝ (fun _ : Point => (2 : ℝ)) x
    exact differentiableAt_const _
  space_twice_differentiable := by
    intro i t k x
    change DifferentiableAt ℝ
      (fun y : Point => coordDeriv k (fun _ : Point => (2 : ℝ)) y) x
    have hfun : (fun y : Point => coordDeriv k (fun _ : Point => (2 : ℝ)) y) =
        fun _ => (0 : ℝ) := by
      funext y
      exact coordDeriv_const k 2 y
    rw [hfun]
    exact differentiableAt_const _

lemma constantSystem_flux_zero (x : Point) (t : ℝ) :
    speciesFlux constantSystem () x t = 0 := by
  funext k
  rw [speciesFlux_apply]
  simp only [constantSystem, migrationCoefficient, electrochemicalCoefficient,
    witnessConstants]
  have hc : coordDeriv k (fun y : Point => (2 : ℝ)) x = 0 :=
    coordDeriv_const k 2 x
  have hp : coordDeriv k zeroPotential x = 0 := zeroPotential_coordDeriv k x
  rw [hc, hp]
  simp

lemma constantSystem_balance : SatisfiesSpeciesBalance constantSystem := by
  intro i x t
  have hder : deriv (fun _ : ℝ => (2 : ℝ)) t = 0 := deriv_const t 2
  have hflux : (fun y : Point => speciesFlux constantSystem i y t) =
      fun _ => 0 := by
    funext y
    exact constantSystem_flux_zero y t
  have hdiv : divergence (fun y : Point => speciesFlux constantSystem i y t) x = 0 := by
    rw [hflux]
    unfold divergence
    simp
  have hprod : constantSystem.production i x t = 0 := rfl
  rw [hprod]
  change deriv (fun _ : ℝ => (2 : ℝ)) t +
    divergence (fun y : Point => speciesFlux constantSystem i y t) x = 0
  rw [hder, hdiv]
  simp

lemma volume_unitBox :
    volume.real (Set.Icc (0 : Point) (1 : Point)) = 1 := by
  change (volume (Set.Icc (0 : Point) (1 : Point))).toReal = 1
  have hle : (0 : Point) ≤ (1 : Point) := by
    intro i
    norm_num
  rw [Real.volume_Icc_pi_toReal hle]
  simp

lemma constant_box_amount (t : ℝ) :
    boxAmount constantSystem () (0 : Point) (1 : Point) t = 2 := by
  unfold boxAmount
  change (∫ _ in Set.Icc (0 : Point) (1 : Point), (2 : ℝ)) = 2
  rw [setIntegral_const]
  simp [volume_unitBox]

lemma constant_boundary_flux_zero (t : ℝ) :
    boxBoundaryFlux (0 : Point) (1 : Point)
      (fun x => speciesFlux constantSystem () x t) = 0 := by
  unfold boxBoundaryFlux
  simp [constantSystem_flux_zero]

noncomputable def constantSmooth : SmoothNernstPlanckSystem Unit where
  system := constantSystem
  potential_smooth := by
    change ContDiff ℝ 2 (fun _ : Point => (0 : ℝ))
    exact contDiff_const
  space_smooth := by
    intro i t
    change ContDiff ℝ 2 (fun _ : Point => (2 : ℝ))
    exact contDiff_const
  concentration_joint_smooth := by
    intro i
    change ContDiff ℝ 1 (fun _ : ℝ × Point => (2 : ℝ))
    exact contDiff_const
  production_joint_smooth := by
    intro i
    change ContDiff ℝ 1 (fun _ : ℝ × Point => (0 : ℝ))
    exact contDiff_const

theorem witness_box_amount_bundle :
    0 < boxAmount constantSystem () (0 : Point) (1 : Point) 0 ∧
    (∀ t₁ t₂ : ℝ,
      boxAmount constantSystem () (0 : Point) (1 : Point) t₁ =
        boxAmount constantSystem () (0 : Point) (1 : Point) t₂) := by
  refine ⟨?_, ?_⟩
  · rw [constant_box_amount]
    norm_num
  · intro t₁ t₂
    exact box_total_amount_conserved constantSmooth constantSystem_balance ()
      (0 : Point) (1 : Point) (by intro i; norm_num)
      (fun x t => by change (0 : ℝ) = 0; rfl)
      (fun t => constant_boundary_flux_zero t) t₁ t₂

lemma constant_box_charge (t : ℝ) :
    boxCharge constantSystem (0 : Point) (1 : Point) t = 2 := by
  have hval : ∀ x : Point,
      chargeDensity constantSystem x t = (2 : ℝ) := by
    intro x
    unfold chargeDensity
    simp [constantSystem, witnessConstants]
  unfold boxCharge
  have hfun : (fun x : Point => chargeDensity constantSystem x t) = fun _ => (2 : ℝ) := by
    funext x
    exact hval x
  rw [hfun, setIntegral_const]
  simp [volume_unitBox]

theorem witness_box_charge_bundle :
    0 < boxCharge constantSystem (0 : Point) (1 : Point) 0 ∧
    (∀ t₁ t₂ : ℝ,
      boxCharge constantSystem (0 : Point) (1 : Point) t₁ =
        boxCharge constantSystem (0 : Point) (1 : Point) t₂) := by
  refine ⟨?_, ?_⟩
  · rw [constant_box_charge]
    norm_num
  · intro t₁ t₂
    exact box_charge_conserved constantSmooth constantSystem_balance
      (0 : Point) (1 : Point) (by intro i; norm_num)
      (fun i x t => by change (0 : ℝ) = 0; rfl)
      (fun i t => constant_boundary_flux_zero t) t₁ t₂

theorem witness_smooth_system_nonempty : Nonempty (SmoothNernstPlanckSystem Unit) :=
  ⟨zeroFluxSmooth⟩

theorem witness_domain_nonempty : Nonempty SmoothDomain :=
  ⟨boxDomain (0 : Point) (1 : Point) (by intro i; norm_num)⟩


end NPFLUX
