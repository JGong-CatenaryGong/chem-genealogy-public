import Definitions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open scoped BigOperators Topology
open Filter

namespace LPB

variable {ι : Type*} [Fintype ι]

/-! ## Basic positivity and the linearization identity -/

lemma eCharge_pos (E : Electrolyte ι) : 0 < E.constants.eCharge :=
  E.constants.eCharge_pos

lemma kB_pos (E : Electrolyte ι) : 0 < E.constants.kB :=
  E.constants.kB_pos

lemma denominator_pos (E : Electrolyte ι) :
    0 < E.ε * E.constants.kB * E.T :=
  mul_pos (mul_pos E.ε_pos E.constants.kB_pos) E.T_pos

/-- Bulk electroneutrality with the elementary-charge factor included. -/
lemma sum_z_e_n_eq_zero (E : Electrolyte ι) :
    ∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i = 0 := by
  calc
    (∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i)
        = ∑ i, E.constants.eCharge * ((E.z i : ℝ) * E.n i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
    _ = E.constants.eCharge * ∑ i, (E.z i : ℝ) * E.n i := by
          rw [Finset.mul_sum]
    _ = 0 := by rw [E.electroneutral, mul_zero]

/-- The quadratic first-order sum equals `e² ψ (k_B T)⁻¹ ∑ n_i z_i²`. -/
lemma sum_linearized_quadratic (E : Electrolyte ι) (ψ : ℝ) :
    (∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i *
        ((E.z i : ℝ) * E.constants.eCharge * ψ / (E.constants.kB * E.T)))
      = (E.constants.eCharge) ^ 2 * ψ / (E.constants.kB * E.T) *
        ∑ i, E.n i * (E.z i : ℝ) ^ 2 := by
  have hkB : E.constants.kB ≠ 0 := ne_of_gt E.constants.kB_pos
  have hT : E.T ≠ 0 := ne_of_gt E.T_pos
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  field_simp [hkB, hT]

/-- The first-order expansion of the ionic charge density:
using bulk electroneutrality, the constant term cancels and the linear term is
`-e² ψ (k_B T)⁻¹ ∑ n_i z_i²`. -/
lemma linearizedChargeDensity_eq (E : Electrolyte ι) (ψ : ℝ) :
    linearizedChargeDensity E ψ =
      -((E.constants.eCharge) ^ 2 * ψ / (E.constants.kB * E.T) *
          ∑ i, E.n i * (E.z i : ℝ) ^ 2) := by
  unfold linearizedChargeDensity
  have hsplit :
      (∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i *
          (1 - (E.z i : ℝ) * E.constants.eCharge * ψ / (E.constants.kB * E.T)))
        = (∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i)
          - ∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i *
              ((E.z i : ℝ) * E.constants.eCharge * ψ / (E.constants.kB * E.T)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hsplit, sum_z_e_n_eq_zero E, zero_sub, sum_linearized_quadratic E ψ]

/-- Linearizing the Poisson–Boltzmann source under bulk electroneutrality yields
the Helmholtz source `κ² ψ`. -/
theorem linearizedSource_eq_kappaSq_mul (E : Electrolyte ι) (ψ : ℝ) :
    linearizedSource E ψ = kappaSq E * ψ := by
  unfold linearizedSource kappaSq
  rw [linearizedChargeDensity_eq E ψ]
  have hε : E.ε ≠ 0 := ne_of_gt E.ε_pos
  have hkB : E.constants.kB ≠ 0 := ne_of_gt E.constants.kB_pos
  have hT : E.T ≠ 0 := ne_of_gt E.T_pos
  field_simp [hε, hkB, hT]

/-- Decomposition of the nonlinear source into its linearized part plus the
exponential Taylor remainder. -/
theorem nonlinearSource_eq_linearizedSource_add_remainder (E : Electrolyte ι) (ψ : ℝ) :
    nonlinearSource E ψ = linearizedSource E ψ + linearizationRemainder E ψ := by
  unfold nonlinearSource linearizedSource linearizationRemainder
    linearizedChargeDensity nonlinearChargeDensity
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Nonlinear Poisson–Boltzmann source equals `κ² ψ` plus the exponential Taylor
remainder. -/
theorem nonlinearSource_eq_kappaSq_mul_add_remainder (E : Electrolyte ι) (ψ : ℝ) :
    nonlinearSource E ψ = kappaSq E * ψ + linearizationRemainder E ψ := by
  rw [nonlinearSource_eq_linearizedSource_add_remainder,
    linearizedSource_eq_kappaSq_mul]

/-- Exponential Taylor remainder bound in the weak-potential regime
`|z_i e ψ / (k_B T)| ≤ 1` for every species. -/
theorem abs_linearizationRemainder_le (E : Electrolyte ι) (ψ : ℝ)
    (hsmall : ∀ i, |weakPotentialVariables E ψ i| ≤ 1) :
    |linearizationRemainder E ψ| ≤
      (E.ε)⁻¹ * ∑ i, |(E.z i : ℝ) * E.constants.eCharge * E.n i| *
        (weakPotentialVariables E ψ i) ^ 2 := by
  unfold linearizationRemainder
  have hεinv_nonneg : 0 ≤ (E.ε)⁻¹ := (inv_pos.mpr E.ε_pos).le
  have hεinv_abs : |-(E.ε)⁻¹| = (E.ε)⁻¹ := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr E.ε_pos)]
  rw [abs_mul, hεinv_abs]
  have hterm_abs : ∀ i,
      |(E.z i : ℝ) * E.constants.eCharge * E.n i *
        (boltzmannOccupancy E i ψ -
          (1 - (E.z i : ℝ) * E.constants.eCharge * ψ /
            (E.constants.kB * E.T)))|
        = |(E.z i : ℝ) * E.constants.eCharge * E.n i| *
          |boltzmannOccupancy E i ψ -
            (1 - (E.z i : ℝ) * E.constants.eCharge * ψ /
              (E.constants.kB * E.T))| := by
    intro i
    rw [abs_mul]
  have hterm_bound : ∀ i,
      |(E.z i : ℝ) * E.constants.eCharge * E.n i *
        (boltzmannOccupancy E i ψ -
          (1 - (E.z i : ℝ) * E.constants.eCharge * ψ /
            (E.constants.kB * E.T)))|
        ≤ |(E.z i : ℝ) * E.constants.eCharge * E.n i| *
          (weakPotentialVariables E ψ i) ^ 2 := by
    intro i
    rw [hterm_abs i]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hx : |-(weakPotentialVariables E ψ i)| ≤ 1 := by
      simpa [abs_neg] using hsmall i
    have hTaylor := Real.abs_exp_sub_one_sub_id_le hx
    have hvar : weakPotentialVariables E ψ i =
        (E.z i : ℝ) * E.constants.eCharge * ψ / (E.constants.kB * E.T) := rfl
    have hocc : boltzmannOccupancy E i ψ =
        Real.exp (-(weakPotentialVariables E ψ i)) := by
      unfold boltzmannOccupancy boltzmannExponent weakPotentialVariables
      rfl
    have hTaylor' : |Real.exp (-(weakPotentialVariables E ψ i)) -
        (1 - weakPotentialVariables E ψ i)| ≤
        (weakPotentialVariables E ψ i) ^ 2 := by
      have h := hTaylor
      have hneg : (-(weakPotentialVariables E ψ i)) ^ 2 =
          (weakPotentialVariables E ψ i) ^ 2 := by ring
      rw [hneg] at h
      have hform : Real.exp (-(weakPotentialVariables E ψ i)) -
          (1 - weakPotentialVariables E ψ i) =
          Real.exp (-(weakPotentialVariables E ψ i)) - 1 -
            (-(weakPotentialVariables E ψ i)) := by ring
      rwa [hform]
    simpa [hvar, hocc] using hTaylor'
  -- triangle inequality for the finite sum
  have hsum_abs :
      |∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i *
          (boltzmannOccupancy E i ψ -
            (1 - (E.z i : ℝ) * E.constants.eCharge * ψ /
              (E.constants.kB * E.T)))|
        ≤ ∑ i, |(E.z i : ℝ) * E.constants.eCharge * E.n i *
          (boltzmannOccupancy E i ψ -
            (1 - (E.z i : ℝ) * E.constants.eCharge * ψ /
              (E.constants.kB * E.T)))| :=
    Finset.abs_sum_le_sum_abs _ _
  calc
    (E.ε)⁻¹ * |∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i *
        (boltzmannOccupancy E i ψ -
          (1 - (E.z i : ℝ) * E.constants.eCharge * ψ /
            (E.constants.kB * E.T)))|
        ≤ (E.ε)⁻¹ * ∑ i, |(E.z i : ℝ) * E.constants.eCharge * E.n i *
          (boltzmannOccupancy E i ψ -
            (1 - (E.z i : ℝ) * E.constants.eCharge * ψ /
              (E.constants.kB * E.T)))| := by
          exact mul_le_mul_of_nonneg_left hsum_abs hεinv_nonneg
    _ ≤ (E.ε)⁻¹ * ∑ i, |(E.z i : ℝ) * E.constants.eCharge * E.n i| *
          (weakPotentialVariables E ψ i) ^ 2 := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_bound i)
            hεinv_nonneg

/-! ## Screening constant and Debye length -/

/-- `κ²` is nonnegative for every electrolyte. -/
theorem kappaSq_nonneg (E : Electrolyte ι) : 0 ≤ kappaSq E := by
  unfold kappaSq
  have hden : 0 < E.ε * E.constants.kB * E.T := denominator_pos E
  have hcoef : 0 ≤ (E.constants.eCharge) ^ 2 / (E.ε * E.constants.kB * E.T) :=
    div_nonneg (sq_nonneg _) hden.le
  have hsum : 0 ≤ ∑ i, E.n i * (E.z i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_lt (E.n_pos i)) (sq_nonneg _)
  exact mul_nonneg hcoef hsum

/-- If some species carries nonzero charge number, then `κ² > 0`. -/
theorem kappaSq_pos_of_charged (E : Electrolyte ι) (i0 : ι) (hz : E.z i0 ≠ 0) :
    0 < kappaSq E := by
  unfold kappaSq
  have hden : 0 < E.ε * E.constants.kB * E.T := denominator_pos E
  have hcoef : 0 < (E.constants.eCharge) ^ 2 / (E.ε * E.constants.kB * E.T) :=
    div_pos (sq_pos_of_ne_zero (ne_of_gt E.constants.eCharge_pos)) hden
  have hzR : (E.z i0 : ℝ) ≠ 0 := by exact_mod_cast hz
  have hterm : 0 < E.n i0 * (E.z i0 : ℝ) ^ 2 :=
    mul_pos (E.n_pos i0) (sq_pos_of_ne_zero hzR)
  have hle : E.n i0 * (E.z i0 : ℝ) ^ 2 ≤
      ∑ i, E.n i * (E.z i : ℝ) ^ 2 :=
    Finset.single_le_sum
      (fun i _ => mul_nonneg (le_of_lt (E.n_pos i)) (sq_nonneg _))
      (Finset.mem_univ i0)
  exact mul_pos hcoef (lt_of_lt_of_le hterm hle)

/-- The inverse Debye length is positive whenever `κ² > 0`. -/
theorem kappa_pos_of_charged (E : Electrolyte ι) (i0 : ι) (hz : E.z i0 ≠ 0) :
    0 < kappa E :=
  Real.sqrt_pos.mpr (kappaSq_pos_of_charged E i0 hz)

/-- `κ² = (κ)²`. -/
theorem kappa_sq_eq_kappaSq (E : Electrolyte ι) :
    (kappa E) ^ 2 = kappaSq E :=
  Real.sq_sqrt (kappaSq_nonneg E)

/-- The Debye length is positive whenever `κ > 0`. -/
theorem debyeLength_pos_of_charged (E : Electrolyte ι) (i0 : ι) (hz : E.z i0 ≠ 0) :
    0 < debyeLength E := by
  unfold debyeLength
  exact inv_pos.mpr (kappa_pos_of_charged E i0 hz)

/-- `κ · λ_D = 1` when `κ > 0`. -/
theorem kappa_mul_debyeLength (E : Electrolyte ι) (i0 : ι) (hz : E.z i0 ≠ 0) :
    kappa E * debyeLength E = 1 := by
  unfold debyeLength
  exact mul_inv_cancel₀ (ne_of_gt (kappa_pos_of_charged E i0 hz))

/-- `λ_D = κ⁻¹` by definition. -/
theorem debyeLength_eq_inv_kappa (E : Electrolyte ι) :
    debyeLength E = (kappa E)⁻¹ := rfl

/-! ## Planar exponential decay and uniqueness of the decaying solution -/

lemma planarPotential_hasDerivAt (E : Electrolyte ι) (ψ0 x : ℝ) :
    HasDerivAt (planarPotential E ψ0)
      (-(kappa E) * planarPotential E ψ0 x) x := by
  unfold planarPotential
  have hlin : HasDerivAt (fun y : ℝ => -(kappa E) * y) (-(kappa E)) x := by
    simpa using (hasDerivAt_id' x).const_mul (-(kappa E))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(kappa E) * y))
      (Real.exp (-(kappa E) * x) * (-(kappa E))) x := hlin.exp
  have hmul := hexp.const_mul ψ0
  convert hmul using 1
  ring

lemma deriv_planarPotential (E : Electrolyte ι) (ψ0 : ℝ) :
    deriv (planarPotential E ψ0) =
      fun y => -(kappa E) * planarPotential E ψ0 y := by
  funext y
  exact (planarPotential_hasDerivAt E ψ0 y).deriv

lemma planarPotential_secondDeriv (E : Electrolyte ι) (ψ0 x : ℝ) :
    secondDeriv (planarPotential E ψ0) x =
      kappaSq E * planarPotential E ψ0 x := by
  unfold secondDeriv
  rw [deriv_planarPotential E ψ0]
  have h := (planarPotential_hasDerivAt E ψ0 x).const_mul (-(kappa E))
  have hderiv : deriv (fun y => -(kappa E) * planarPotential E ψ0 y) x =
      -(kappa E) * (-(kappa E) * planarPotential E ψ0 x) := h.deriv
  rw [hderiv]
  calc
    -(kappa E) * (-(kappa E) * planarPotential E ψ0 x)
        = (kappa E) ^ 2 * planarPotential E ψ0 x := by ring
    _ = kappaSq E * planarPotential E ψ0 x := by rw [kappa_sq_eq_kappaSq E]

/-- The planar profile `ψ(x) = ψ0 exp(-κ x)` solves the linearized Helmholtz
equation `ψ'' = κ² ψ`. -/
theorem planar_solution_satisfies_helmholtz (E : Electrolyte ι) (ψ0 : ℝ) :
    SatisfiesLinearizedPBE1D E (planarPotential E ψ0) := by
  intro x
  exact planarPotential_secondDeriv E ψ0 x

/-- The planar profile has surface value `ψ(0) = ψ0`. -/
theorem planar_solution_boundary (E : Electrolyte ι) (ψ0 : ℝ) :
    planarPotential E ψ0 0 = ψ0 := by
  unfold planarPotential
  simp

/-- The planar profile tends to `0` as `x → +∞` when `κ > 0`. -/
theorem planar_solution_tendsto_zero (E : Electrolyte ι) (ψ0 : ℝ)
    (hκ : 0 < kappa E) :
    Tendsto (planarPotential E ψ0) atTop (𝓝 0) := by
  unfold planarPotential
  have hid : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hκx : Tendsto (fun x : ℝ => kappa E * x) atTop atTop :=
    hid.const_mul_atTop hκ
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(kappa E * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hκx
  have hexp : Tendsto (fun x : ℝ => Real.exp (-(kappa E) * x)) atTop (𝓝 0) := by
    simpa only [neg_mul] using hexp0
  have hmul := hexp.const_mul ψ0
  simpa [mul_zero] using hmul

/-- Uniqueness of the decaying planar solution: if `u` solves `u'' = κ² u` on `ℝ`
with `u(0) = ψ0` and `u(x) → 0` as `x → +∞`, then `u(x) = ψ0 exp(-κ x)`. -/
theorem planar_decay_solution_unique (E : Electrolyte ι) (ψ0 : ℝ) (u : ℝ → ℝ)
    (hu_diff : Differentiable ℝ u)
    (hu_second : Differentiable ℝ (deriv u))
    (hode : ∀ x, secondDeriv u x = kappaSq E * u x)
    (hu0 : u 0 = ψ0)
    (hdecay : Tendsto u atTop (𝓝 0))
    (hκ : 0 < kappa E) :
    ∀ x, u x = planarPotential E ψ0 x := by
  let κ := kappa E
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have hκ2 : κ * κ = kappaSq E := by
    rw [← sq]
    exact kappa_sq_eq_kappaSq E
  let F1 : ℝ → ℝ := fun y => (deriv u y + κ * u y) * Real.exp (-(κ) * y)
  let F2 : ℝ → ℝ := fun y => (deriv u y - κ * u y) * Real.exp (κ * y)
  have hF1 : ∀ y, HasDerivAt F1 0 y := by
    intro y
    have hu : HasDerivAt u (deriv u y) y := (hu_diff y).hasDerivAt
    have hdu : HasDerivAt (deriv u) (deriv (deriv u) y) y :=
      (hu_second y).hasDerivAt
    have hv : HasDerivAt (fun z => deriv u z + κ * u z)
        (deriv (deriv u) y + κ * deriv u y) y :=
      hdu.add (hu.const_mul κ)
    have hlin : HasDerivAt (fun z : ℝ => -(κ) * z) (-(κ)) y := by
      simpa using (hasDerivAt_id' y).const_mul (-(κ))
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (-(κ) * z))
        (Real.exp (-(κ) * y) * (-(κ))) y := hlin.exp
    have hprod := hv.mul hexp
    have hderiv_eq :
        (deriv (deriv u) y + κ * deriv u y) * Real.exp (-(κ) * y) +
          (deriv u y + κ * u y) * (Real.exp (-(κ) * y) * (-(κ))) = 0 := by
      have hodey : deriv (deriv u) y = kappaSq E * u y := hode y
      rw [hodey, ← hκ2]
      ring
    exact hprod.congr_deriv hderiv_eq
  have hF2 : ∀ y, HasDerivAt F2 0 y := by
    intro y
    have hu : HasDerivAt u (deriv u y) y := (hu_diff y).hasDerivAt
    have hdu : HasDerivAt (deriv u) (deriv (deriv u) y) y :=
      (hu_second y).hasDerivAt
    have hw : HasDerivAt (fun z => deriv u z - κ * u z)
        (deriv (deriv u) y - κ * deriv u y) y :=
      hdu.sub (hu.const_mul κ)
    have hlin : HasDerivAt (fun z : ℝ => κ * z) κ y := by
      simpa using (hasDerivAt_id' y).const_mul κ
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (κ * z))
        (Real.exp (κ * y) * κ) y := hlin.exp
    have hprod := hw.mul hexp
    have hderiv_eq :
        (deriv (deriv u) y - κ * deriv u y) * Real.exp (κ * y) +
          (deriv u y - κ * u y) * (Real.exp (κ * y) * κ) = 0 := by
      have hodey : deriv (deriv u) y = kappaSq E * u y := hode y
      rw [hodey, ← hκ2]
      ring
    exact hprod.congr_deriv hderiv_eq
  have hF1_const : ∀ y, F1 y = F1 0 := by
    have hdiff : Differentiable ℝ F1 := fun y => (hF1 y).differentiableAt
    have hderiv : ∀ y, deriv F1 y = 0 := fun y => (hF1 y).deriv
    intro y
    exact is_const_of_deriv_eq_zero hdiff hderiv y 0
  have hF2_const : ∀ y, F2 y = F2 0 := by
    have hdiff : Differentiable ℝ F2 := fun y => (hF2 y).differentiableAt
    have hderiv : ∀ y, deriv F2 y = 0 := fun y => (hF2 y).deriv
    intro y
    exact is_const_of_deriv_eq_zero hdiff hderiv y 0
  let C1 := F1 0
  let C2 := F2 0
  have hexp_pos_mul : ∀ y : ℝ,
      Real.exp (-(κ) * y) * Real.exp (κ * y) = 1 := by
    intro y
    rw [← Real.exp_add]
    have hsum : -(κ) * y + κ * y = 0 := by ring
    rw [hsum, Real.exp_zero]
  have hexp_neg_mul : ∀ y : ℝ,
      Real.exp (κ * y) * Real.exp (-(κ) * y) = 1 := by
    intro y
    rw [mul_comm]
    exact hexp_pos_mul y
  have hC1 : ∀ y, deriv u y + κ * u y = C1 * Real.exp (κ * y) := by
    intro y
    have h := hF1_const y
    have hmul : (deriv u y + κ * u y) * Real.exp (-(κ) * y) =
        C1 := h
    calc
      deriv u y + κ * u y
          = (deriv u y + κ * u y) * 1 := by rw [mul_one]
      _ = (deriv u y + κ * u y) *
            (Real.exp (-(κ) * y) * Real.exp (κ * y)) := by rw [hexp_pos_mul y]
      _ = ((deriv u y + κ * u y) * Real.exp (-(κ) * y)) *
            Real.exp (κ * y) := by ring
      _ = C1 * Real.exp (κ * y) := by rw [hmul]
  have hC2 : ∀ y, deriv u y - κ * u y = C2 * Real.exp (-(κ) * y) := by
    intro y
    have h := hF2_const y
    have hmul : (deriv u y - κ * u y) * Real.exp (κ * y) =
        C2 := h
    calc
      deriv u y - κ * u y
          = (deriv u y - κ * u y) * 1 := by rw [mul_one]
      _ = (deriv u y - κ * u y) *
            (Real.exp (κ * y) * Real.exp (-(κ) * y)) := by rw [hexp_neg_mul y]
      _ = ((deriv u y - κ * u y) * Real.exp (κ * y)) *
            Real.exp (-(κ) * y) := by ring
      _ = C2 * Real.exp (-(κ) * y) := by rw [hmul]
  have hu_formula : ∀ y, 2 * κ * u y =
      C1 * Real.exp (κ * y) - C2 * Real.exp (-(κ) * y) := by
    intro y
    have h1 := hC1 y
    have h2 := hC2 y
    have hsub : (deriv u y + κ * u y) - (deriv u y - κ * u y) =
        C1 * Real.exp (κ * y) - C2 * Real.exp (-(κ) * y) := by
      rw [h1, h2]
    have hlhs : (deriv u y + κ * u y) - (deriv u y - κ * u y) =
        2 * κ * u y := by ring
    rw [← hlhs]
    exact hsub
  have hu_expr : ∀ y, u y =
      (C1 * Real.exp (κ * y) - C2 * Real.exp (-(κ) * y)) / (2 * κ) := by
    intro y
    have h := hu_formula y
    have h2κ : 2 * κ ≠ 0 := by
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      exact mul_ne_zero h2 hκ_ne
    rw [eq_div_iff h2κ]
    rw [mul_comm]
    exact h
  let A := C1 / (2 * κ)
  let B := C2 / (2 * κ)
  have hu_AB : ∀ y, u y =
      A * Real.exp (κ * y) - B * Real.exp (-(κ) * y) := by
    intro y
    rw [hu_expr y]
    simp only [A, B]
    have h2κ : 2 * κ ≠ 0 := by
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      exact mul_ne_zero h2 hκ_ne
    field_simp [h2κ]
  have hA0 : A = 0 := by
    by_contra hA
    have hApos : 0 < |A| := abs_pos.mpr hA
    have hdecay_ball : ∀ᶠ y in atTop, |u y| < 1 := by
      have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 one_pos
      filter_upwards [hdecay.eventually hmem] with y hy
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hexp_atTop : Tendsto (fun y : ℝ => Real.exp (κ * y)) atTop atTop := by
      have hid : Tendsto (fun y : ℝ => y) atTop atTop := tendsto_id
      have hlin : Tendsto (fun y : ℝ => κ * y) atTop atTop :=
        hid.const_mul_atTop hκ
      exact Real.tendsto_exp_atTop.comp hlin
    have hscale_atTop : Tendsto (fun y : ℝ => |A| * Real.exp (κ * y)) atTop atTop :=
      hexp_atTop.const_mul_atTop hApos
    have hev_scale : ∀ᶠ y in atTop, |B| + 1 ≤ |A| * Real.exp (κ * y) :=
      hscale_atTop.eventually_ge_atTop (|B| + 1)
    have hev_ge0 : ∀ᶠ y in atTop, (0 : ℝ) ≤ y := eventually_ge_atTop 0
    have hev_contr : ∀ᶠ y in atTop, 1 ≤ |u y| := by
      filter_upwards [hdecay_ball, hev_scale, hev_ge0] with y hball hscale hy0
      have hexp_le_one : Real.exp (-(κ) * y) ≤ 1 := by
        have harg : -(κ) * y ≤ 0 := by
          have hky : 0 ≤ κ * y := mul_nonneg hκ.le hy0
          linarith
        exact Real.exp_le_one_iff.mpr harg
      have hB_le : |B| * Real.exp (-(κ) * y) ≤ |B| := by
        have hnonneg : 0 ≤ |B| := abs_nonneg B
        have := mul_le_mul_of_nonneg_left hexp_le_one hnonneg
        simpa using this
      have hu_eq : u y = A * Real.exp (κ * y) - B * Real.exp (-(κ) * y) := hu_AB y
      have hbig : |A| * Real.exp (κ * y) - |B| ≤ |u y| := by
        rw [hu_eq]
        have h1 : |A * Real.exp (κ * y)| = |A| * Real.exp (κ * y) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h2 : |B * Real.exp (-(κ) * y)| =
            |B| * Real.exp (-(κ) * y) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h3 := abs_sub_abs_le_abs_sub
          (A * Real.exp (κ * y)) (B * Real.exp (-(κ) * y))
        rw [h1, h2] at h3
        linarith
      linarith
    rcases (hev_contr.and hdecay_ball).exists with ⟨y, hy1, hy2⟩
    linarith
  have hB_eq : -B = ψ0 := by
    have h0 := hu_AB 0
    simp [hu0, hA0] at h0
    linarith
  intro y
  have h := hu_AB y
  calc
    u y = A * Real.exp (κ * y) - B * Real.exp (-(κ) * y) := h
    _ = (-B) * Real.exp (-(κ) * y) := by rw [hA0]; ring
    _ = ψ0 * Real.exp (-(κ) * y) := by rw [hB_eq]
    _ = planarPotential E ψ0 y := by
          simp [planarPotential, κ]

/-! ## Radial screened Coulomb (Yukawa) potential -/

lemma hasDerivAt_exp_neg_div (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.exp (-(κ) * y) / y)
      (-(Real.exp (-(κ) * r) * (κ * r + 1) / r ^ 2)) r := by
  have hlin : HasDerivAt (fun y : ℝ => -(κ) * y) (-(κ)) r := by
    simpa using (hasDerivAt_id' r).const_mul (-(κ))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(κ) * y))
      (Real.exp (-(κ) * r) * (-(κ))) r := hlin.exp
  have hid : HasDerivAt (fun y : ℝ => y) 1 r := hasDerivAt_id' r
  have hdiv := hexp.div hid hr
  convert hdiv using 1
  field_simp [hr]
  ring

lemma deriv_exp_neg_div_eventuallyEq (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun y : ℝ => Real.exp (-(κ) * y) / y) =ᶠ[𝓝 r]
      fun y => -(Real.exp (-(κ) * y) * (κ * y + 1) / y ^ 2) := by
  have hev : ∀ᶠ y in 𝓝 r, y ≠ 0 := by
    filter_upwards [isOpen_ne.mem_nhds hr] with y hy
    exact hy
  filter_upwards [hev] with y hy
  exact (hasDerivAt_exp_neg_div κ hy).deriv

lemma hasDerivAt_radial_deriv_form (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => -(Real.exp (-(κ) * y) * (κ * y + 1) / y ^ 2))
      (Real.exp (-(κ) * r) * (κ ^ 2 * r ^ 2 + 2 * κ * r + 2) / r ^ 3) r := by
  have hlin : HasDerivAt (fun y : ℝ => -(κ) * y) (-(κ)) r := by
    simpa using (hasDerivAt_id' r).const_mul (-(κ))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(κ) * y))
      (Real.exp (-(κ) * r) * (-(κ))) r := hlin.exp
  have hlin2 : HasDerivAt (fun y : ℝ => κ * y) κ r := by
    simpa using (hasDerivAt_id' r).const_mul κ
  have hv : HasDerivAt (fun y : ℝ => κ * y + 1) κ r := by
    have h := hlin2.add (hasDerivAt_const r (1 : ℝ))
    convert h using 1
    ring
  have hp : HasDerivAt (fun y : ℝ => Real.exp (-(κ) * y) * (κ * y + 1))
      ((Real.exp (-(κ) * r) * (-(κ))) * (κ * r + 1) +
        Real.exp (-(κ) * r) * κ) r := by
    exact hexp.mul hv
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hden : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hdiv := hp.div hpow hden
  have hneg := hdiv.neg
  convert hneg using 1
  field_simp [hr]
  ring

lemma exp_neg_div_radial_helmholtz (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun y : ℝ => Real.exp (-(κ) * y) / y)) r
      + (2 / r) * deriv (fun y : ℝ => Real.exp (-(κ) * y) / y) r
      = κ ^ 2 * (Real.exp (-(κ) * r) / r) := by
  have hg : HasDerivAt (fun y : ℝ => Real.exp (-(κ) * y) / y)
      (-(Real.exp (-(κ) * r) * (κ * r + 1) / r ^ 2)) r :=
    hasDerivAt_exp_neg_div κ hr
  have hderiv_g : deriv (fun y : ℝ => Real.exp (-(κ) * y) / y) r =
      -(Real.exp (-(κ) * r) * (κ * r + 1) / r ^ 2) := hg.deriv
  have heq := deriv_exp_neg_div_eventuallyEq κ hr
  have hderiv2 : deriv (deriv (fun y : ℝ => Real.exp (-(κ) * y) / y)) r =
      deriv (fun y : ℝ => -(Real.exp (-(κ) * y) * (κ * y + 1) / y ^ 2)) r :=
    heq.deriv_eq
  have hform := hasDerivAt_radial_deriv_form κ hr
  have hderiv2_val :
      deriv (deriv (fun y : ℝ => Real.exp (-(κ) * y) / y)) r =
        Real.exp (-(κ) * r) * (κ ^ 2 * r ^ 2 + 2 * κ * r + 2) / r ^ 3 := by
    rw [hderiv2]
    exact hform.deriv
  rw [hderiv2_val, hderiv_g]
  field_simp [hr]
  ring

lemma deriv_screenedCoulomb (ε q κ : ℝ) (r : ℝ) :
    deriv (screenedCoulomb ε q κ) r =
      (q / (4 * Real.pi * ε)) *
        deriv (fun y : ℝ => Real.exp (-(κ) * y) / y) r := by
  unfold screenedCoulomb
  exact deriv_const_mul_field (q / (4 * Real.pi * ε))

lemma deriv_deriv_screenedCoulomb (ε q κ : ℝ) (r : ℝ) :
    deriv (deriv (screenedCoulomb ε q κ)) r =
      (q / (4 * Real.pi * ε)) *
        deriv (deriv (fun y : ℝ => Real.exp (-(κ) * y) / y)) r := by
  have hfun : deriv (screenedCoulomb ε q κ) =
      fun y => (q / (4 * Real.pi * ε)) *
        deriv (fun z : ℝ => Real.exp (-(κ) * z) / z) y := by
    funext y
    exact deriv_screenedCoulomb ε q κ y
  rw [hfun]
  exact deriv_const_mul_field (q / (4 * Real.pi * ε))

/-- The screened Coulomb potential `ψ(r) = q exp(-κ r)/(4π ε r)` satisfies the
radial Helmholtz equation `ψ'' + (2/r) ψ' = κ² ψ` for every `r ≠ 0`. -/
theorem screenedCoulomb_radial_helmholtz (ε q κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (screenedCoulomb ε q κ)) r
      + (2 / r) * deriv (screenedCoulomb ε q κ) r
      = κ ^ 2 * screenedCoulomb ε q κ r := by
  rw [deriv_deriv_screenedCoulomb, deriv_screenedCoulomb]
  have hcore := exp_neg_div_radial_helmholtz κ hr
  calc
    (q / (4 * Real.pi * ε)) *
          deriv (deriv (fun y : ℝ => Real.exp (-(κ) * y) / y)) r
        + (2 / r) * ((q / (4 * Real.pi * ε)) *
          deriv (fun y : ℝ => Real.exp (-(κ) * y) / y) r)
        = (q / (4 * Real.pi * ε)) *
          (deriv (deriv (fun y : ℝ => Real.exp (-(κ) * y) / y)) r
            + (2 / r) * deriv (fun y : ℝ => Real.exp (-(κ) * y) / y) r) := by ring
    _ = (q / (4 * Real.pi * ε)) *
          (κ ^ 2 * (Real.exp (-(κ) * r) / r)) := by rw [hcore]
    _ = κ ^ 2 * screenedCoulomb ε q κ r := by
          rw [show screenedCoulomb ε q κ r =
            (q / (4 * Real.pi * ε)) * (Real.exp (-(κ) * r) / r) from rfl]
          ring

/-- The Yukawa potential for an electrolyte solves the radial linearized
Poisson–Boltzmann equation off the origin. -/
theorem yukawa_radial_helmholtz (E : Electrolyte ι) (q : ℝ) :
    SatisfiesLinearizedPBERadial E (yukawaPotential E q) := by
  intro r hr
  unfold radialLaplacian yukawaPotential
  have h := screenedCoulomb_radial_helmholtz E.ε q (kappa E) hr
  rw [h, kappa_sq_eq_kappaSq E]

/-- The Yukawa potential decays to zero at large radius when `κ > 0`. -/
theorem screenedCoulomb_tendsto_zero (ε q : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun r : ℝ => screenedCoulomb ε q κ r) atTop (𝓝 0) := by
  unfold screenedCoulomb
  have hid : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hlin : Tendsto (fun r : ℝ => κ * r) atTop atTop :=
    hid.const_mul_atTop hκ
  have hexp0 : Tendsto (fun r : ℝ => Real.exp (-(κ * r))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hexp : Tendsto (fun r : ℝ => Real.exp (-(κ) * r)) atTop (𝓝 0) := by
    simpa only [neg_mul] using hexp0
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hprod : Tendsto (fun r : ℝ => Real.exp (-(κ) * r) / r) atTop (𝓝 0) := by
    have h := hexp.mul hinv
    simpa [div_eq_mul_inv] using h
  have hscale := hprod.const_mul (q / (4 * Real.pi * ε))
  simpa [mul_zero] using hscale

theorem yukawa_tendsto_zero (E : Electrolyte ι) (q : ℝ) (hκ : 0 < kappa E) :
    Tendsto (fun r : ℝ => yukawaPotential E q r) atTop (𝓝 0) := by
  unfold yukawaPotential
  exact screenedCoulomb_tendsto_zero E.ε q hκ

/-- As the screening parameter `κ → 0`, the screened Coulomb potential tends
pointwise to the Coulomb potential `q/(4π ε r)`. -/
theorem screenedCoulomb_tendsto_coulomb (ε q r : ℝ) :
    Tendsto (fun κ : ℝ => screenedCoulomb ε q κ r) (𝓝 0)
      (𝓝 (coulombPotential ε q r)) := by
  have harg : Tendsto (fun κ : ℝ => -(κ * r)) (𝓝 0) (𝓝 0) := by
    have hκ : Tendsto (fun κ : ℝ => κ) (𝓝 0) (𝓝 0) := tendsto_id
    have hr : Tendsto (fun _ : ℝ => -r) (𝓝 0) (𝓝 (-r)) := tendsto_const_nhds
    have h := hκ.mul hr
    simpa [mul_neg] using h
  have hexp : Tendsto (fun κ : ℝ => Real.exp (-(κ) * r)) (𝓝 0) (𝓝 1) := by
    have h := Real.tendsto_exp_nhds_zero_nhds_one.comp harg
    simpa only [neg_mul, Function.comp_def, Real.exp_zero] using h
  have hdiv : Tendsto (fun κ : ℝ => Real.exp (-(κ) * r) / r) (𝓝 0)
      (𝓝 (1 / r)) := by
    have hrconst : Tendsto (fun _ : ℝ => r⁻¹) (𝓝 (0 : ℝ)) (𝓝 (r⁻¹)) :=
      tendsto_const_nhds
    have h := hexp.mul hrconst
    simpa [div_eq_mul_inv] using h
  have hscale := hdiv.const_mul (q / (4 * Real.pi * ε))
  simpa [screenedCoulomb, coulombPotential, div_eq_mul_inv, mul_zero,
    mul_assoc] using hscale

/-- The card's fractional form of the Yukawa potential for `r ≠ 0`. -/
theorem yukawaPotential_eq_card_form (E : Electrolyte ι) (q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    yukawaPotential E q r =
      q * Real.exp (-(kappa E) * r) / (4 * Real.pi * E.ε * r) := by
  unfold yukawaPotential screenedCoulomb
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hε : E.ε ≠ 0 := ne_of_gt E.ε_pos
  field_simp [hr, hpi, hε]

/-- At zero potential the nonlinear source vanishes by bulk electroneutrality. -/
theorem nonlinearSource_zero (E : Electrolyte ι) :
    nonlinearSource E 0 = 0 := by
  unfold nonlinearSource nonlinearChargeDensity boltzmannOccupancy boltzmannExponent
  simp [sum_z_e_n_eq_zero E]

/-- At zero potential the linearized source also vanishes. -/
theorem linearizedSource_zero (E : Electrolyte ι) :
    linearizedSource E 0 = 0 := by
  rw [linearizedSource_eq_kappaSq_mul E 0, mul_zero]

/-- Bundled main theorem: linearization of the Poisson–Boltzmann source under
weak potentials and bulk electroneutrality, the screening constant `κ²` and Debye
length `λ_D = κ⁻¹`, the exponential planar solution with its boundary value,
decay and uniqueness, and the radial screened Coulomb solution with decay and
Coulomb limit. -/
theorem lpb_main_theorem (E : Electrolyte ι) (i0 : ι) (hz : E.z i0 ≠ 0)
    (ψ0 q : ℝ) :
    (∀ ψ, linearizedSource E ψ = kappaSq E * ψ) ∧
    (∀ ψ, nonlinearSource E ψ = kappaSq E * ψ + linearizationRemainder E ψ) ∧
    (0 < kappaSq E) ∧
    (0 < debyeLength E) ∧
    (kappa E * debyeLength E = 1) ∧
    (SatisfiesLinearizedPBE1D E (planarPotential E ψ0)) ∧
    (planarPotential E ψ0 0 = ψ0) ∧
    (Tendsto (planarPotential E ψ0) atTop (𝓝 0)) ∧
    (∀ u : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, secondDeriv u x = kappaSq E * u x) → u 0 = ψ0 →
      Tendsto u atTop (𝓝 0) → ∀ x, u x = planarPotential E ψ0 x) ∧
    (SatisfiesLinearizedPBERadial E (yukawaPotential E q)) ∧
    (Tendsto (fun r : ℝ => yukawaPotential E q r) atTop (𝓝 0)) ∧
    (∀ r : ℝ, Tendsto (fun κ' : ℝ => screenedCoulomb E.ε q κ' r) (𝓝 0)
      (𝓝 (coulombPotential E.ε q r))) ∧
    (∀ r : ℝ, r ≠ 0 →
      yukawaPotential E q r =
        q * Real.exp (-(kappa E) * r) / (4 * Real.pi * E.ε * r)) := by
  have hκ : 0 < kappa E := kappa_pos_of_charged E i0 hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ
    exact linearizedSource_eq_kappaSq_mul E ψ
  · intro ψ
    exact nonlinearSource_eq_kappaSq_mul_add_remainder E ψ
  · exact kappaSq_pos_of_charged E i0 hz
  · exact debyeLength_pos_of_charged E i0 hz
  · exact kappa_mul_debyeLength E i0 hz
  · exact planar_solution_satisfies_helmholtz E ψ0
  · exact planar_solution_boundary E ψ0
  · exact planar_solution_tendsto_zero E ψ0 hκ
  · intro u hu hu2 hode hu0 hdecay
    exact planar_decay_solution_unique E ψ0 u hu hu2 hode hu0 hdecay hκ
  · exact yukawa_radial_helmholtz E q
  · exact yukawa_tendsto_zero E q hκ
  · intro r
    exact screenedCoulomb_tendsto_coulomb E.ε q r
  · intro r hr
    exact yukawaPotential_eq_card_form E q hr

/-- If a planar potential satisfies the nonlinear Poisson–Boltzmann equation,
then its Laplacian equals `κ² ψ` plus the pointwise exponential Taylor
remainder. -/
theorem nonlinearPBE_eq_linearized_add_remainder (E : Electrolyte ι)
    (ψ : ℝ → ℝ) (hpbe : SatisfiesNonlinearPBE1D E ψ) (x : ℝ) :
    secondDeriv ψ x = kappaSq E * ψ x + linearizationRemainder E (ψ x) := by
  rw [hpbe x, nonlinearSource_eq_kappaSq_mul_add_remainder]

/-- If a radial potential away from the origin satisfies the nonlinear
Poisson–Boltzmann equation, its radial Laplacian equals `κ² ψ` plus the
pointwise exponential Taylor remainder. -/
theorem nonlinearPBERadial_eq_linearized_add_remainder (E : Electrolyte ι)
    (ψ : ℝ → ℝ) (hpbe : SatisfiesNonlinearPBERadial E ψ) (r : ℝ) (hr : r ≠ 0) :
    radialLaplacian ψ r = kappaSq E * ψ r + linearizationRemainder E (ψ r) := by
  rw [hpbe r hr, nonlinearSource_eq_kappaSq_mul_add_remainder]

/-- When the linearization remainder vanishes, a planar nonlinear solution is
an exact solution of the linearized Helmholtz equation `ψ'' = κ² ψ`. -/
theorem linearizedPBE_of_remainder_zero (E : Electrolyte ι) (ψ : ℝ → ℝ)
    (hpbe : SatisfiesNonlinearPBE1D E ψ)
    (hrem : ∀ x, linearizationRemainder E (ψ x) = 0) :
    SatisfiesLinearizedPBE1D E ψ := by
  intro x
  rw [nonlinearPBE_eq_linearized_add_remainder E ψ hpbe x, hrem x, add_zero]

/-- When the linearization remainder vanishes, a radial nonlinear solution is
an exact solution of the radial linearized Helmholtz equation off the origin. -/
theorem linearizedPBERadial_of_remainder_zero (E : Electrolyte ι) (ψ : ℝ → ℝ)
    (hpbe : SatisfiesNonlinearPBERadial E ψ)
    (hrem : ∀ r, linearizationRemainder E (ψ r) = 0) :
    SatisfiesLinearizedPBERadial E ψ := by
  intro r hr
  rw [nonlinearPBERadial_eq_linearized_add_remainder E ψ hpbe r hr, hrem r, add_zero]

end LPB
