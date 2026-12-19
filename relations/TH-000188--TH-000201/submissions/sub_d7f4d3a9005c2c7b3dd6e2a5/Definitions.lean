/-
  Bridge definitions for the relation between TH-000188 (Cottrell potential-step
  diffusion current) and TH-000201 (Nernst–Planck electrodiffusion and current
  conservation).

  The left model is a one-dimensional semi-infinite planar diffusion problem with
  an ideal potential step and an infinitely fast surface reaction.  The right
  model is a multi-species ideal-dilute Nernst–Planck system in three space
  dimensions with an electrostatic potential, production rates and explicit
  regularity fields.

  The bridge below embeds the left model into the right model class as a
  single-species, zero-field, source-free Nernst–Planck system:

  * one species `Unit`, with `z = 1` and the Cottrell diffusivity `D`;
  * zero electrostatic potential (`potential = 0`), hence zero migration;
  * zero production;
  * the Cottrell similarity profile carried along the coordinate `x₀` of
    `Point = Fin 3 → ℝ`;
  * a positive smooth time reparametrization `cottrellTime τ₀` which equals the
    identity for `t ≥ τ₀`.  The left profile is singular at the physical
    time `t = 0` (the short-time limit of `erf(x₀/(2√(Dt)))` is a sign
    function), while the right structure demands first time differentiability
    and second space differentiability at *all* real times.  The reparametrization
    keeps the right structure's regularity fields satisfiable and reproduces the
    physical Cottrell time `τ = t` on the window `t ≥ τ₀`; the bridge is therefore
    local in time, with the window threshold kept as an explicit parameter.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace ChemRelation

open COTTRELL NPFLUX

noncomputable section

/-! ## Coordinate-lift dictionary -/

/-- Coordinate derivative of a field lifted from a one-dimensional profile:
for `g` differentiable at `x₀`, the coordinate derivative of `y ↦ g (y 0)` is
`g' (x₀)` in the `0`-direction and `0` in the other two directions. -/
lemma coordDeriv_lift {g : ℝ → ℝ} {g' : ℝ} {x : NPFLUX.Point} (k : Fin 3)
    (hg : HasDerivAt g g' (x 0)) :
    NPFLUX.coordDeriv k (fun y : NPFLUX.Point => g (y 0)) x =
      if k = 0 then g' else 0 := by
  unfold NPFLUX.coordDeriv
  have hcomp : HasFDerivAt (fun y : NPFLUX.Point => g (y 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ g').comp NPFLUX.coord0Map) x := by
    have h1 : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ g') (x 0) := hg.hasFDerivAt
    have h2 : HasFDerivAt NPFLUX.coord0Map NPFLUX.coord0Map x :=
      NPFLUX.coord0Map.hasFDerivAt
    exact h1.comp x h2
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    NPFLUX.coord0Map_axis, smul_eq_mul]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

/-! ## Time reparametrization -/

/-- Smooth positive time reparametrization with `cottrellTime τ₀ t = t` for
`t ≥ τ₀`.  It is the identity on the physical window and bends the time axis
below the window so that the field stays smooth at all real times. -/
def cottrellTime (τ0 : ℝ) (t : ℝ) : ℝ :=
  t + (1 / τ0) * (t - τ0 / 2) ^ 2 * (1 - Real.smoothTransition (2 * t / τ0 - 1))

lemma cottrellTime_of_le {τ0 t : ℝ} (hτ0 : 0 < τ0) (h : t ≤ τ0 / 2) :
    cottrellTime τ0 t = t + (1 / τ0) * (t - τ0 / 2) ^ 2 := by
  unfold cottrellTime
  have hs : Real.smoothTransition (2 * t / τ0 - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have h2 : 2 * t / τ0 ≤ 1 := (div_le_one hτ0).mpr (by linarith)
    linarith
  rw [hs]
  ring

lemma cottrellTime_of_ge {τ0 t : ℝ} (hτ0 : 0 < τ0) (h : τ0 ≤ t) :
    cottrellTime τ0 t = t := by
  unfold cottrellTime
  have hs : Real.smoothTransition (2 * t / τ0 - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have h2 : 2 ≤ 2 * t / τ0 := by
      rw [le_div_iff₀ hτ0]
      linarith
    linarith
  rw [hs]
  ring

/-- The reparametrized time is strictly positive for all real `t`. -/
lemma cottrellTime_pos {τ0 : ℝ} (hτ0 : 0 < τ0) (t : ℝ) : 0 < cottrellTime τ0 t := by
  by_cases ht : t ≤ τ0 / 2
  · rw [cottrellTime_of_le hτ0 ht]
    have hEq : t + (1 / τ0) * (t - τ0 / 2) ^ 2 = (t ^ 2 + τ0 ^ 2 / 4) / τ0 := by
      field_simp
      ring
    rw [hEq]
    positivity
  · have ht' : τ0 / 2 ≤ t := le_of_lt (not_le.mp ht)
    have h1 : 0 ≤ (1 - Real.smoothTransition (2 * t / τ0 - 1)) := by
      have := Real.smoothTransition.le_one (2 * t / τ0 - 1)
      linarith
    have h2 : 0 ≤ (1 / τ0) * (t - τ0 / 2) ^ 2 * (1 - Real.smoothTransition (2 * t / τ0 - 1)) := by
      positivity
    have ht0 : 0 < t := by linarith
    unfold cottrellTime
    linarith

lemma cottrellTime_differentiable {τ0 : ℝ} (hτ0 : 0 < τ0) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => cottrellTime τ0 s) t := by
  unfold cottrellTime
  have h1 : DifferentiableAt ℝ (fun s : ℝ => 1 - Real.smoothTransition (2 * s / τ0 - 1)) t := by
    have hs : DifferentiableAt ℝ (fun s : ℝ => Real.smoothTransition (2 * s / τ0 - 1)) t := by
      have hlin : DifferentiableAt ℝ (fun s : ℝ => 2 * s / τ0 - 1) t := by
        fun_prop
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.comp
        t hlin
    exact (differentiableAt_const (1 : ℝ)).sub hs
  have h2 : DifferentiableAt ℝ
      (fun s : ℝ => (1 / τ0) * (s - τ0 / 2) ^ 2 * (1 - Real.smoothTransition (2 * s / τ0 - 1))) t := by
    have hsq : DifferentiableAt ℝ (fun s : ℝ => (s - τ0 / 2) ^ 2) t := by fun_prop
    exact (hsq.const_mul (1 / τ0)).mul h1
  exact (differentiableAt_id).add h2

lemma cottrellTime_deriv_one {τ0 t : ℝ} (hτ0 : 0 < τ0) (h : τ0 < t) :
    deriv (fun s : ℝ => cottrellTime τ0 s) t = 1 := by
  have hev : (fun s : ℝ => cottrellTime τ0 s) =ᶠ[nhds t] fun s : ℝ => s := by
    filter_upwards [eventually_gt_nhds h] with s hs
    exact cottrellTime_of_ge hτ0 (le_of_lt hs)
  exact ((hasDerivAt_id t).congr_of_eventuallyEq hev).deriv

/-! ## Lifted profile differentiability -/

lemma profile_lift_coordDeriv (M : COTTRELL.CottrellModel) (τ : ℝ) (hτ : 0 < τ)
    (k : Fin 3) (x : NPFLUX.Point) :
    NPFLUX.coordDeriv k (fun y : NPFLUX.Point => M.profile (y 0) τ) x =
      if k = 0 then deriv (fun ξ : ℝ => M.profile ξ τ) (x 0) else 0 := by
  rw [coordDeriv_lift k (COTTRELL.hasDerivAt_profile_x M hτ (x 0)),
    (COTTRELL.hasDerivAt_profile_x M hτ (x 0)).deriv]

lemma profile_lift_space_differentiable (M : COTTRELL.CottrellModel) (τ : ℝ) (hτ : 0 < τ)
    (x : NPFLUX.Point) :
    DifferentiableAt ℝ (fun y : NPFLUX.Point => M.profile (y 0) τ) x := by
  have h1 : DifferentiableAt ℝ (fun y : NPFLUX.Point => y 0) x :=
    NPFLUX.coord0Map.differentiableAt
  have h2 : DifferentiableAt ℝ (fun ξ : ℝ => M.profile ξ τ) (x 0) :=
    (COTTRELL.hasDerivAt_profile_x M hτ (x 0)).differentiableAt
  exact h2.comp x h1

lemma profile_lift_space_twice (M : COTTRELL.CottrellModel) (τ : ℝ) (hτ : 0 < τ)
    (k : Fin 3) (x : NPFLUX.Point) :
    DifferentiableAt ℝ
      (fun y : NPFLUX.Point =>
        NPFLUX.coordDeriv k (fun z : NPFLUX.Point => M.profile (z 0) τ) y) x := by
  have hEq : (fun y : NPFLUX.Point =>
        NPFLUX.coordDeriv k (fun z : NPFLUX.Point => M.profile (z 0) τ) y)
      = fun y : NPFLUX.Point => (if k = 0 then deriv (fun ξ : ℝ => M.profile ξ τ) (y 0) else 0) := by
    funext y
    exact profile_lift_coordDeriv M τ hτ k y
  rw [hEq]
  by_cases hk : k = 0
  · simp only [hk, if_true]
    have h2 : DifferentiableAt ℝ (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η τ) ξ) (x 0) :=
      (COTTRELL.hasDerivAt_profile_xx M hτ (x 0)).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : NPFLUX.Point => y 0) x :=
      NPFLUX.coord0Map.differentiableAt
    have h := h2.comp x h1
    simpa [Function.comp_def] using h
  · simp only [hk, if_false]
    exact differentiableAt_const 0

/-! ## The bridged Nernst–Planck system -/

/-- The Nernst–Planck system built from a Cottrell model on the time window
`t ≥ τ₀`: one monovalent species, Cottrell diffusivity, zero potential (no
migration), no production, and the Cottrell similarity profile in the
`0`-coordinate evaluated at the reparametrized time `cottrellTime τ₀ t`. -/
def cottrellSystem (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0) :
    NPFLUX.NernstPlanckSystem Unit where
  constants := M.constants
  T := 1
  T_pos := by norm_num
  D := fun _ => M.D
  D_pos := fun _ => M.D_pos
  z := fun _ => 1
  potential := fun _ => 0
  concentration := fun _ x t => M.profile (x 0) (cottrellTime τ0 t)
  production := fun _ _ _ => 0
  potential_differentiable := by
    intro x
    exact differentiableAt_const 0
  potential_twice_differentiable := by
    intro k x
    have hfun : (fun y : NPFLUX.Point =>
        NPFLUX.coordDeriv k (fun _ : NPFLUX.Point => (0 : ℝ)) y) = fun _ => (0 : ℝ) := by
      funext y
      exact NPFLUX.coordDeriv_const k 0 y
    rw [hfun]
    exact differentiableAt_const 0
  time_differentiable := by
    intro i x t
    have hP : DifferentiableAt ℝ (fun τ : ℝ => M.profile (x 0) τ) (cottrellTime τ0 t) :=
      (COTTRELL.hasDerivAt_profile_t M (cottrellTime_pos hτ0 t) (x 0)).differentiableAt
    have hψ : DifferentiableAt ℝ (fun s : ℝ => cottrellTime τ0 s) t :=
      cottrellTime_differentiable hτ0 t
    exact hP.comp t hψ
  space_differentiable := by
    intro i t x
    exact profile_lift_space_differentiable M (cottrellTime τ0 t) (cottrellTime_pos hτ0 t) x
  space_twice_differentiable := by
    intro i t k x
    exact profile_lift_space_twice M (cottrellTime τ0 t) (cottrellTime_pos hτ0 t) k x

/-! ## Bridge package and main relation statement -/

/-- The bridge package: the structural dictionary between the two artifacts,
together with the window threshold `τ₀ > 0` and the physical Cottrell time `τ`.

* `species`: the bridged system has a single monovalent species with the
  Cottrell diffusivity;
* `fieldFree`: the electrostatic potential vanishes identically, so the
  migration flux vanishes;
* `sourceFree`: the production rate vanishes identically;
* `profileWindow`: on the physical window `t ≥ τ₀` the Nernst–Planck
  concentration field is the Cottrell similarity profile at the same time;
* `timeShift`: below the window the time axis is reparametrized by
  `cottrellTime`, which is a convention needed only to satisfy the right
  structure's global regularity fields, and does not affect the window. -/
structure BridgePackage (M : COTTRELL.CottrellModel) (τ0 τ : ℝ) (hτ0 : 0 < τ0) : Prop where
  window : τ0 < τ
  species : ∀ (i : Unit), (cottrellSystem M τ0 hτ0).z i = 1
  diffusivity : (cottrellSystem M τ0 hτ0).D () = M.D
  fieldFree : ∀ x : NPFLUX.Point, (cottrellSystem M τ0 hτ0).potential x = 0
  sourceFree : ∀ (i : Unit) (x : NPFLUX.Point) (s : ℝ),
    (cottrellSystem M τ0 hτ0).production i x s = 0
  profileWindow : ∀ (x : NPFLUX.Point) (s : ℝ), τ0 ≤ s →
    (cottrellSystem M τ0 hτ0).concentration () x s = M.profile (x 0) s
  timeShift : ∀ (x : NPFLUX.Point) (s : ℝ), τ0 ≤ s →
    cottrellTime τ0 s = s

/-- The main relation statement for a Cottrell model `M` and a physical Cottrell
time `τ > 0`: with the bridge package at threshold `τ₀ = τ/2`, at time `τ`

1. the Nernst–Planck species balance holds for the Cottrell field
   (`balance`);
2. the Nernst–Planck species flux is purely diffusive, i.e. migration vanishes
   (`flux`);
3. the Cottrell faradaic current equals `n A` times the magnitude of the
   Nernst–Planck current density at the electrode surface (`current`);
4. the local charge balance of the right theory holds at the Cottrell field
   (`chargeBalance`);
5. the electrode surface flux is strictly negative, so the Cottrell field is
   not a zero-flux Boltzmann state (`surfaceFluxNeg`). -/
def RelationStatement (M : COTTRELL.CottrellModel) (τ : ℝ) (hτ : 0 < τ) : Prop :=
  let S := cottrellSystem M (τ / 2) (by positivity)
  BridgePackage M (τ / 2) τ (by positivity) ∧
  (∀ x : NPFLUX.Point,
    deriv (fun s : ℝ => S.concentration () x s) τ +
      NPFLUX.divergence (fun y : NPFLUX.Point => NPFLUX.speciesFlux S () y τ) x = 0) ∧
  (∀ (x : NPFLUX.Point) (k : Fin 3),
    NPFLUX.speciesFlux S () x τ k =
      if k = 0 then (-M.D * deriv (fun ξ : ℝ => M.profile ξ τ) (x 0)) else 0) ∧
  (M.current τ =
    M.n * M.A * (-(NPFLUX.currentDensity S (0 : NPFLUX.Point) τ 0))) ∧
  (∀ x : NPFLUX.Point,
    deriv (fun s : ℝ => NPFLUX.chargeDensity S x s) τ +
      NPFLUX.divergence (fun y : NPFLUX.Point => NPFLUX.currentDensity S y τ) x = 0) ∧
  NPFLUX.speciesFlux S () (0 : NPFLUX.Point) τ 0 < 0

end

end ChemRelation
