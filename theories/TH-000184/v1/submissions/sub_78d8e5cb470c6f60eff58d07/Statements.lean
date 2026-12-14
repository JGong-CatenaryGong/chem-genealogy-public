import Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lindemann mechanism: statements and proofs

The model is the steady-state collisional-activation mechanism of the theory
card.  The positive domain of the collision-partner concentration is `[M] > 0`;
the low-pressure limit is taken along the right neighbourhood `𝓝[>] 0`, and the
high-pressure limit along `atTop`.  Asymptotic equivalence `∼` is formalized as
the ratio tending to `1`.
-/

namespace LINDEMANN

open ChemLean.Kernel
open Filter Set
open scoped Topology

/-! ## Dimension consistency checks -/

/-- A bimolecular rate constant times two concentrations has the dimension of
a product formation rate. -/
theorem bimolecular_rate_dimension_consistent :
    bimolecularRateConstantDim + Dimension.concentration + Dimension.concentration =
      productRateDim := by
  decide

/-- A unimolecular rate coefficient times a concentration has the dimension of
a product formation rate. -/
theorem unimolecular_rate_dimension_consistent :
    unimolecularRateConstantDim + Dimension.concentration = productRateDim := by
  decide

/-! ## Steady-state intermediate and product rate -/

/-- The positive rate constants unpack to positivity of all three constants. -/
theorem LindemannMechanism.unpack (mech : LindemannMechanism) :
    0 < mech.k1 ∧ 0 < mech.km1 ∧ 0 < mech.k2 :=
  ⟨mech.k1_pos, mech.km1_pos, mech.k2_pos⟩

/-- The denominator `k_{-1}[M] + k_2` is strictly positive for `[M] > 0`. -/
theorem steadyState_denom_pos (mech : LindemannMechanism) {M : ℝ} (hM : 0 < M) :
    0 < mech.km1 * M + mech.k2 :=
  add_pos (mul_pos mech.km1_pos hM) mech.k2_pos

/-- At the steady-state concentration, the net production rate of `A*` is zero:
`k_1[A][M] - k_{-1}[A*]_ss[M] - k_2[A*]_ss = 0`. -/
theorem steadyState_netRate_zero (mech : LindemannMechanism) (A : ℝ) {M : ℝ}
    (hM : 0 < M) :
    intermediateNetRate mech A (steadyStateIntermediate mech A M) M = 0 := by
  have hD : mech.km1 * M + mech.k2 ≠ 0 := (steadyState_denom_pos mech hM).ne'
  have hD' : M * mech.km1 + mech.k2 ≠ 0 := by
    simpa [mul_comm] using hD
  unfold intermediateNetRate steadyStateIntermediate
  field_simp [hD, hD']
  ring

/-- The steady-state concentration is the unique concentration of `A*` at which
the net production rate vanishes. -/
theorem steadyState_unique (mech : LindemannMechanism) (A Astar : ℝ) {M : ℝ}
    (hM : 0 < M) (hzero : intermediateNetRate mech A Astar M = 0) :
    Astar = steadyStateIntermediate mech A M := by
  have hD : mech.km1 * M + mech.k2 ≠ 0 := (steadyState_denom_pos mech hM).ne'
  have hmul : (mech.km1 * M + mech.k2) * Astar = mech.k1 * A * M := by
    unfold intermediateNetRate at hzero
    nlinarith [hzero]
  unfold steadyStateIntermediate
  rw [eq_div_iff hD]
  linarith [hmul]

/-- The steady-state marker interface from `ChemLean.Kernel.Kinetics`, inhabited
by the algebraic steady-state solution. -/
noncomputable def steadyStateApproxFor (mech : LindemannMechanism) (A : ℝ) {M : ℝ}
    (hM : 0 < M) : SteadyStateApprox :=
  { intermediateRate := fun _ =>
      intermediateNetRate mech A (steadyStateIntermediate mech A M) M
    isSteady := fun _ => steadyState_netRate_zero mech A hM }

/-- The steady-state product rate obeys the effective first-order rate law
`v = k_uni([M]) [A]`. -/
theorem productRate_eq_effectiveRateCoefficient (mech : LindemannMechanism) (A : ℝ)
    {M : ℝ} (hM : 0 < M) :
    productRate mech A M = effectiveRateCoefficient mech M * A := by
  have hD : mech.km1 * M + mech.k2 ≠ 0 := (steadyState_denom_pos mech hM).ne'
  unfold productRate steadyStateIntermediate effectiveRateCoefficient
  field_simp [hD]

/-- Bundled steady-state rate law: existence and uniqueness of the steady-state
intermediate, and `v = k_uni([M])[A]`. -/
theorem lindemann_steadyState_rate_law (mech : LindemannMechanism) :
    (∀ A M, 0 < M →
      intermediateNetRate mech A (steadyStateIntermediate mech A M) M = 0 ∧
      (∀ Astar, intermediateNetRate mech A Astar M = 0 →
        Astar = steadyStateIntermediate mech A M) ∧
      productRate mech A M = effectiveRateCoefficient mech M * A) := by
  intro A M hM
  exact ⟨steadyState_netRate_zero mech A hM,
    fun Astar hzero => steadyState_unique mech A Astar hM hzero,
    productRate_eq_effectiveRateCoefficient mech A hM⟩

/-! ## Properties of the effective rate coefficient -/

/-- Positivity of `k_uni([M])` on `[M] > 0`. -/
theorem effectiveRateCoefficient_pos (mech : LindemannMechanism) {M : ℝ}
    (hM : 0 < M) : 0 < effectiveRateCoefficient mech M := by
  unfold effectiveRateCoefficient
  exact div_pos (mul_pos (mul_pos mech.k1_pos mech.k2_pos) hM)
    (steadyState_denom_pos mech hM)

/-- The derivative of `k_uni([M])` is
`k_1 k_2^2 / (k_{-1}[M] + k_2)^2`. -/
theorem hasDerivAt_effectiveRateCoefficient (mech : LindemannMechanism) {M : ℝ}
    (hM : 0 < M) :
    HasDerivAt (effectiveRateCoefficient mech)
      (mech.k1 * mech.k2 ^ 2 / (mech.km1 * M + mech.k2) ^ 2) M := by
  have hD : mech.km1 * M + mech.k2 ≠ 0 := (steadyState_denom_pos mech hM).ne'
  have hnum : HasDerivAt (fun x : ℝ => mech.k1 * mech.k2 * x) (mech.k1 * mech.k2) M := by
    simpa using (hasDerivAt_id' (x := M)).const_mul (mech.k1 * mech.k2)
  have hden : HasDerivAt (fun x : ℝ => mech.km1 * x + mech.k2) mech.km1 M := by
    have hlin : HasDerivAt (fun x : ℝ => mech.km1 * x) mech.km1 M := by
      simpa using (hasDerivAt_id' (x := M)).const_mul mech.km1
    simpa using hlin.add_const mech.k2
  have hdiv := hnum.div hden hD
  convert hdiv using 1
  · ext x
    unfold effectiveRateCoefficient
    simp only [Pi.div_apply]
  · have hsimpl : mech.k1 * mech.k2 * (mech.km1 * M + mech.k2) -
        mech.k1 * mech.k2 * M * mech.km1 = mech.k1 * mech.k2 ^ 2 := by ring
    rw [hsimpl]

/-- Pointwise derivative formula for `k_uni([M])`. -/
theorem deriv_effectiveRateCoefficient (mech : LindemannMechanism) {M : ℝ}
    (hM : 0 < M) :
    deriv (effectiveRateCoefficient mech) M =
      mech.k1 * mech.k2 ^ 2 / (mech.km1 * M + mech.k2) ^ 2 :=
  (hasDerivAt_effectiveRateCoefficient mech hM).deriv

/-- The derivative formula is strictly positive on `[M] > 0`. -/
theorem derivative_effectiveRateCoefficient_pos (mech : LindemannMechanism) {M : ℝ}
    (hM : 0 < M) :
    0 < mech.k1 * mech.k2 ^ 2 / (mech.km1 * M + mech.k2) ^ 2 := by
  have hD := steadyState_denom_pos mech hM
  exact div_pos (mul_pos mech.k1_pos (pow_pos mech.k2_pos 2)) (pow_pos hD 2)

/-- The derivative of `k_uni` is strictly positive on `[M] > 0`. -/
theorem deriv_effectiveRateCoefficient_pos (mech : LindemannMechanism) {M : ℝ}
    (hM : 0 < M) : 0 < deriv (effectiveRateCoefficient mech) M := by
  rw [deriv_effectiveRateCoefficient mech hM]
  exact derivative_effectiveRateCoefficient_pos mech hM

/-- Strict monotonicity of `k_uni` in the collision-partner concentration on
`[M] > 0`. -/
theorem effectiveRateCoefficient_strictMonoOn (mech : LindemannMechanism) :
    StrictMonoOn (effectiveRateCoefficient mech) (Set.Ioi 0) := by
  intro M1 hM1 M2 hM2 hlt
  have h1 : 0 < M1 := hM1
  have h2 : 0 < M2 := hM2
  have hD1 := steadyState_denom_pos mech h1
  have hD2 := steadyState_denom_pos mech h2
  unfold effectiveRateCoefficient
  rw [div_lt_div_iff₀ hD1 hD2]
  have hkprod : 0 < mech.k1 * mech.k2 ^ 2 :=
    mul_pos mech.k1_pos (pow_pos mech.k2_pos 2)
  have hdiff : 0 < M2 - M1 := sub_pos.mpr hlt
  nlinarith [mul_pos hkprod hdiff]

/-- Reciprocal linear form:
`k_uni^{-1} = k_{-1}/(k_1 k_2) + 1/(k_1 [M])`. -/
theorem effectiveRateCoefficient_inv (mech : LindemannMechanism) {M : ℝ}
    (hM : 0 < M) :
    (effectiveRateCoefficient mech M)⁻¹ =
      mech.km1 / (mech.k1 * mech.k2) + 1 / (mech.k1 * M) := by
  have hD : mech.km1 * M + mech.k2 ≠ 0 := (steadyState_denom_pos mech hM).ne'
  have hk1 : mech.k1 ≠ 0 := mech.k1_pos.ne'
  have hk2 : mech.k2 ≠ 0 := mech.k2_pos.ne'
  have hMne : M ≠ 0 := hM.ne'
  unfold effectiveRateCoefficient
  field_simp [hD, hk1, hk2, hMne]

/-- Positivity of the finite high-pressure rate-constant limit. -/
theorem highPressureLimit_pos (mech : LindemannMechanism) :
    0 < mech.k1 * mech.k2 / mech.km1 :=
  div_pos (mul_pos mech.k1_pos mech.k2_pos) mech.km1_pos

/-! ## Low- and high-pressure limits -/

/-- Low-pressure asymptotic equivalence `k_uni ∼ k_1[M]` as `[M] → 0^+`,
expressed as `k_uni([M]) / (k_1[M]) → 1`. -/
theorem effectiveRateCoefficient_lowPressure (mech : LindemannMechanism) :
    Tendsto (fun M : ℝ => effectiveRateCoefficient mech M / (mech.k1 * M))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlim_aux : Tendsto (fun M : ℝ => mech.k2 / (mech.km1 * M + mech.k2))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hid : Tendsto (fun M : ℝ => M) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hden : Tendsto (fun M : ℝ => mech.km1 * M + mech.k2)
        (𝓝[>] (0 : ℝ)) (𝓝 (mech.km1 * 0 + mech.k2)) := by
      exact (hid.const_mul mech.km1).add_const mech.k2
    have hne : mech.km1 * 0 + mech.k2 ≠ 0 := by
      simpa using mech.k2_pos.ne'
    have hdiv : Tendsto (fun M : ℝ => mech.k2 / (mech.km1 * M + mech.k2))
        (𝓝[>] (0 : ℝ)) (𝓝 (mech.k2 / (mech.km1 * 0 + mech.k2))) :=
      tendsto_const_nhds.div hden hne
    have hval : mech.k2 / (mech.km1 * 0 + mech.k2) = 1 := by
      field_simp [mech.k2_pos.ne']
      ring
    rwa [hval] at hdiv
  refine hlim_aux.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hMpos : 0 < M := hM
  have hD : mech.km1 * M + mech.k2 ≠ 0 := (steadyState_denom_pos mech hMpos).ne'
  have hk1M : mech.k1 * M ≠ 0 := mul_ne_zero mech.k1_pos.ne' hMpos.ne'
  unfold effectiveRateCoefficient
  field_simp [hD, hk1M, mech.k1_pos.ne']

/-- High-pressure limit `k_uni([M]) → k_1 k_2 / k_{-1}` as `[M] → ∞`. -/
theorem effectiveRateCoefficient_highPressure (mech : LindemannMechanism) :
    Tendsto (effectiveRateCoefficient mech) atTop
      (𝓝 (mech.k1 * mech.k2 / mech.km1)) := by
  have hinv : Tendsto (fun M : ℝ => mech.k2 / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun M : ℝ => mech.km1 + mech.k2 / M) atTop (𝓝 mech.km1) := by
    simpa using tendsto_const_nhds.add hinv
  have hlim : Tendsto (fun M : ℝ => mech.k1 * mech.k2 / (mech.km1 + mech.k2 / M))
      atTop (𝓝 ((mech.k1 * mech.k2) / mech.km1)) :=
    tendsto_const_nhds.div hden mech.km1_pos.ne'
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hMpos : 0 < M := hM
  have hMne : M ≠ 0 := hMpos.ne'
  have hD : mech.km1 * M + mech.k2 ≠ 0 := (steadyState_denom_pos mech hMpos).ne'
  have hD2 : mech.km1 + mech.k2 / M ≠ 0 := by
    exact (add_pos mech.km1_pos (div_pos mech.k2_pos hMpos)).ne'
  unfold effectiveRateCoefficient
  field_simp [hMne, hD, hD2]

/-- Bundled pressure-falloff properties of `k_uni`: strict monotonicity,
positivity, the derivative formula and its positivity, the reciprocal linear
form, and both pressure limits. -/
theorem lindemann_pressure_falloff (mech : LindemannMechanism) :
    StrictMonoOn (effectiveRateCoefficient mech) (Set.Ioi 0) ∧
    (∀ M > 0, 0 < effectiveRateCoefficient mech M) ∧
    (∀ M > 0, HasDerivAt (effectiveRateCoefficient mech)
      (mech.k1 * mech.k2 ^ 2 / (mech.km1 * M + mech.k2) ^ 2) M) ∧
    (∀ M > 0, 0 < mech.k1 * mech.k2 ^ 2 / (mech.km1 * M + mech.k2) ^ 2) ∧
    (∀ M > 0, (effectiveRateCoefficient mech M)⁻¹ =
      mech.km1 / (mech.k1 * mech.k2) + 1 / (mech.k1 * M)) ∧
    Tendsto (fun M : ℝ => effectiveRateCoefficient mech M / (mech.k1 * M))
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (effectiveRateCoefficient mech) atTop
      (𝓝 (mech.k1 * mech.k2 / mech.km1)) := by
  refine ⟨effectiveRateCoefficient_strictMonoOn mech,
    fun M hM => effectiveRateCoefficient_pos mech hM,
    fun M hM => hasDerivAt_effectiveRateCoefficient mech hM,
    fun M hM => derivative_effectiveRateCoefficient_pos mech hM,
    fun M hM => effectiveRateCoefficient_inv mech hM,
    effectiveRateCoefficient_lowPressure mech,
    effectiveRateCoefficient_highPressure mech⟩

/-- Low-pressure product-rate limit: for every fixed reactant concentration `A`,
`v([M]) / (k_1 [M]) → A` as `[M] → 0^+`. -/
theorem productRate_lowPressure_limit (mech : LindemannMechanism) (A : ℝ) :
    Tendsto (fun M : ℝ => productRate mech A M / (mech.k1 * M))
      (𝓝[>] (0 : ℝ)) (𝓝 A) := by
  have hUni := effectiveRateCoefficient_lowPressure mech
  have hEq : (fun M : ℝ => productRate mech A M / (mech.k1 * M))
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun M : ℝ => (effectiveRateCoefficient mech M / (mech.k1 * M)) * A) := by
    filter_upwards [self_mem_nhdsWithin] with M hM
    have hMpos : 0 < M := hM
    rw [productRate_eq_effectiveRateCoefficient mech A hMpos]
    ring
  have hlim : Tendsto
      (fun M : ℝ => (effectiveRateCoefficient mech M / (mech.k1 * M)) * A)
      (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    simpa using hUni.mul (tendsto_const_nhds (x := A) (f := 𝓝[>] (0 : ℝ)))
  exact (tendsto_congr' hEq).2 hlim

/-- Normalized low-pressure equivalence `v ∼ k_1[A][M]` for `[A] > 0`. -/
theorem productRate_lowPressure_equiv (mech : LindemannMechanism) {A : ℝ}
    (hA : 0 < A) :
    Tendsto (fun M : ℝ => productRate mech A M / (mech.k1 * A * M))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine (effectiveRateCoefficient_lowPressure mech).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hMpos : 0 < M := hM
  rw [productRate_eq_effectiveRateCoefficient mech A hMpos]
  field_simp [mech.k1_pos.ne', hA.ne', hMpos.ne']

/-- High-pressure product-rate limit: for every fixed reactant concentration
`A`, `v → (k_1 k_2 / k_{-1}) A` as `[M] → ∞`, the first-order high-pressure
regime. -/
theorem productRate_highPressure_limit (mech : LindemannMechanism) (A : ℝ) :
    Tendsto (fun M : ℝ => productRate mech A M) atTop
      (𝓝 ((mech.k1 * mech.k2 / mech.km1) * A)) := by
  have hUni := effectiveRateCoefficient_highPressure mech
  have hEq : (fun M : ℝ => productRate mech A M) =ᶠ[atTop]
      (fun M : ℝ => effectiveRateCoefficient mech M * A) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact productRate_eq_effectiveRateCoefficient mech A hM
  have hlim : Tendsto (fun M : ℝ => effectiveRateCoefficient mech M * A)
      atTop (𝓝 ((mech.k1 * mech.k2 / mech.km1) * A)) :=
    hUni.mul (tendsto_const_nhds (x := A) (f := atTop))
  exact (tendsto_congr' hEq).2 hlim

end LINDEMANN
