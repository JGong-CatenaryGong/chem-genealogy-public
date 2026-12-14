/-
  Main statements and proofs for TH-000197: Classical Equipartition for
  Independent Quadratic Degrees.

  TH-000197 主陈述与证明。所有结果均从经典正则分布与一维高斯积分出发，
  不引入理论卡之外的物理桥前提；唯一额外显式前提是浴配分因子存在且非零
  （即 `hZ0`，对应卡面 “Whenever Z and the second moment exist”）。
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter
open ChemLean.Kernel
open scoped BigOperators Topology

namespace EQUIPART

/-! ## One-dimensional Gaussian integrals -/

/-- Card formula `∫_{-∞}^{∞} exp(-b q²) dq = √(π / b)`.
    卡片中的一维高斯积分公式 `∫ exp(-b q²) dq = √(π / b)`。 -/
theorem gaussian_integral_formula (b : ℝ) :
    ∫ x : ℝ, Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) :=
  integral_gaussian b

lemma inverseTemperature_pos {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    0 < inverseTemperature kB T := by
  unfold inverseTemperature
  positivity

lemma gaussianZ_pos {b : ℝ} (hb : 0 < b) :
    0 < ∫ q : ℝ, Real.exp (-b * q ^ 2) := by
  rw [gaussian_integral_formula b]
  exact Real.sqrt_pos.2 (div_pos Real.pi_pos hb)

lemma exp_neg_mul_eq_exp {β a q : ℝ} :
    Real.exp (-(β * a * q ^ 2)) = Real.exp (-(β * a) * q ^ 2) := by
  rw [show -(β * a * q ^ 2) = -(β * a) * q ^ 2 by ring]

lemma integrable_sq_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ)) (by norm_num)
  simpa using h

lemma tendsto_abs_x_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
  simpa using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb 1

lemma tendsto_x_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_abs_x_mul_exp_neg_mul_sq hb
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at h
  have htop : Tendsto (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := h.2
  refine htop.congr' ?_
  filter_upwards with x
  simp [Real.norm_eq_abs]

lemma tendsto_x_mul_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_abs_x_mul_exp_neg_mul_sq hb
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at h
  have hbot : Tendsto (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := h.1
  refine hbot.congr' ?_
  filter_upwards with x
  simp [Real.norm_eq_abs]

/-- Card second-moment integral
    `∫_{-∞}^{∞} q² exp(-b q²) dq = √π / [2 b^{3/2}]` written as
    `√π / (2 b √b)`. Proved by integration by parts on `u = q`,
    `v = exp(-b q²)` and the Gaussian decay at `±∞`.
    卡片中的二阶矩积分公式，通过分部积分与 Gaussian 衰减证明。 -/
theorem gaussian_second_moment_integral {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt Real.pi / (2 * b * Real.sqrt b) := by
  let u : ℝ → ℝ := fun x => x
  let v : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  let u' : ℝ → ℝ := fun _ => 1
  let v' : ℝ → ℝ := fun x => (-2 * b * x) * Real.exp (-b * x ^ 2)
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) volume :=
    integrable_sq_exp_neg_mul_sq hb
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := by
    intro x _
    change HasDerivAt (fun y : ℝ => y) 1 x
    exact hasDerivAt_id x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have hx : HasDerivAt (fun y : ℝ => -b * y ^ 2) (2 * (-b) * x) x := by
      have hpow := (hasDerivAt_pow 2 x).const_mul (-b)
      convert hpow using 1
      ring
    have hexp := hx.exp
    have hfun : v = fun y : ℝ => Real.exp (-b * y ^ 2) := rfl
    rw [hfun]
    convert hexp using 1
    ring
  have huv' : Integrable (u * v') volume := by
    have h := hint2.const_mul (-2 * b)
    refine h.congr ?_
    filter_upwards with x
    simp [u, v']
    ring
  have hu'v : Integrable (u' * v) volume := by
    have h := integrable_exp_neg_mul_sq hb
    refine h.congr ?_
    filter_upwards with x
    simp [u', v]
  have h_bot : Tendsto (u * v) atBot (𝓝 (0 : ℝ)) := by
    have h := tendsto_x_mul_exp_neg_mul_sq_atBot hb
    refine h.congr' ?_
    filter_upwards with x
    simp [u, v]
  have h_top : Tendsto (u * v) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_x_mul_exp_neg_mul_sq_atTop hb
    refine h.congr' ?_
    filter_upwards with x
    simp [u, v]
  have hIBP := integral_mul_deriv_eq_deriv_mul (u := u) (v := v) (u' := u') (v' := v')
    hu hv huv' hu'v h_bot h_top
  have hlhs : ∫ x : ℝ, u x * v' x =
      (-2 * b) * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) := by
    have hfun : (fun x : ℝ => u x * v' x) =
        fun x : ℝ => (-2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
      funext x
      simp [u, v']
      ring
    rw [hfun, integral_const_mul]
  have hrhs : ∫ x : ℝ, u' x * v x = Real.sqrt (Real.pi / b) := by
    have hfun : (fun x : ℝ => u' x * v x) = fun x : ℝ => Real.exp (-b * x ^ 2) := by
      funext x
      simp [u', v]
    rw [hfun]
    exact gaussian_integral_formula b
  rw [hlhs, hrhs] at hIBP
  have hI : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt (Real.pi / b) / (2 * b) := by
    have hb2 : 2 * b ≠ 0 := by positivity
    have h := hIBP
    have : (-2 * b) * (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) =
        - Real.sqrt (Real.pi / b) := by
      simpa using h
    field_simp [hb2] at this ⊢
    linarith
  rw [hI]
  have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt Real.pi / Real.sqrt b :=
    Real.sqrt_div Real.pi_pos.le b
  rw [hsqrt]
  have hbne : b ≠ 0 := ne_of_gt hb
  have hsqrtpos : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hb)
  field_simp [hbne, hsqrtpos]

/-- Equivalent form `∫ q² exp(-b q²) dq = √(π/b) / (2 b)`.
    等价形式方便与分母高斯积分相除。 -/
theorem gaussian_second_moment_integral_eq_sqrt_div {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt (Real.pi / b) / (2 * b) := by
  rw [gaussian_second_moment_integral hb, Real.sqrt_div Real.pi_pos.le b]
  have hbne : b ≠ 0 := ne_of_gt hb
  have hsqrt : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hb)
  field_simp [hbne, hsqrt]

/-- For `a, b > 0`,
    `(∫ a q² exp(-b q²) dq) / (∫ exp(-b q²) dq) = a / (2 b)`.
    二次型观测量的一维 Gaussian 比值为 `a / (2 b)`。 -/
theorem gaussian_form_mean {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    (∫ x : ℝ, a * x ^ 2 * Real.exp (-b * x ^ 2)) /
      (∫ x : ℝ, Real.exp (-b * x ^ 2)) = a / (2 * b) := by
  have hnum : (fun x : ℝ => a * x ^ 2 * Real.exp (-b * x ^ 2)) =
      fun x : ℝ => a * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
    funext x; ring
  rw [hnum, integral_const_mul, gaussian_second_moment_integral_eq_sqrt_div hb,
    gaussian_integral_formula b]
  have hpos : 0 < Real.sqrt (Real.pi / b) :=
    Real.sqrt_pos.2 (div_pos Real.pi_pos hb)
  have hne : Real.sqrt (Real.pi / b) ≠ 0 := ne_of_gt hpos
  field_simp [hne]

/-- Using `β > 0`, `a > 0` and `b = β a`:
    `(∫ a q² exp(-β a q²) dq) / (∫ exp(-β a q²) dq) = 1 / (2β)`.
    与 `a` 无关的均分结果。 -/
theorem gaussian_quadratic_mean {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    (∫ q : ℝ, a * q ^ 2 * Real.exp (-(β * a * q ^ 2))) /
      (∫ q : ℝ, Real.exp (-(β * a * q ^ 2))) = 1 / (2 * β) := by
  have hb : 0 < β * a := mul_pos hβ ha
  have hexp1 : (fun q : ℝ => Real.exp (-(β * a * q ^ 2))) =
      fun q : ℝ => Real.exp (-(β * a) * q ^ 2) := by
    funext q
    rw [show -(β * a * q ^ 2) = -(β * a) * q ^ 2 by ring]
  have hexp2 : (fun q : ℝ => a * q ^ 2 * Real.exp (-(β * a * q ^ 2))) =
      fun q : ℝ => a * q ^ 2 * Real.exp (-(β * a) * q ^ 2) := by
    funext q
    rw [show -(β * a * q ^ 2) = -(β * a) * q ^ 2 by ring]
  rw [hexp1, hexp2]
  rw [gaussian_form_mean (b := β * a) hb ha]
  field_simp [ha.ne', hβ.ne']

/-- With `β = (k_B T)⁻¹`, the Gaussian ratio is `k_B T / 2`.
    取 `β = (k_B T)⁻¹` 时得到卡片中的 `k_B T / 2`。 -/
theorem gaussian_quadratic_equipartition {kB T a : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (ha : 0 < a) :
    (∫ q : ℝ, a * q ^ 2 * Real.exp (-(inverseTemperature kB T * a * q ^ 2))) /
      (∫ q : ℝ, Real.exp (-(inverseTemperature kB T * a * q ^ 2))) = kB * T / 2 := by
  have hβ : 0 < inverseTemperature kB T := inverseTemperature_pos hkB hT
  rw [gaussian_quadratic_mean hβ ha]
  have hkT : kB * T ≠ 0 := by positivity
  unfold inverseTemperature
  field_simp [hkT]

/-! ## Canonical single-mode expectation -/

/-- Classical canonical expectation of a single unconstrained quadratic mode
    `a q²` in a factorized phase space `α × ℝ` with bath Hamiltonian `H_0(z')`
    independent of `q`.  The hypothesis `hZ0` states that the bath partition
    factor `∫ exp(-β H_0) dμ` exists and is nonzero.
    单无约束二次模式的正则期望；`hZ0` 表示浴配分因子存在且非零。 -/
theorem canonical_single_mode_equipartition
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (H0 : α → ℝ) {a kB T : ℝ}
    (ha : 0 < a) (hkB : 0 < kB) (hT : 0 < T)
    (hZ0 : (∫ z' : α, Real.exp (-(inverseTemperature kB T * H0 z')) ∂μ) ≠ 0) :
    canonicalExpectation μ (inverseTemperature kB T)
        (singleModeHamiltonian H0 a) (quadraticEnergyContribution a) =
      kB * T / 2 := by
  set β := inverseTemperature kB T with hβdef
  have hβ : 0 < β := inverseTemperature_pos hkB hT
  have hb : 0 < β * a := mul_pos hβ ha
  set Z0 : ℝ := ∫ z' : α, Real.exp (-(β * H0 z')) ∂μ with hZ0def
  set Zq : ℝ := ∫ q : ℝ, Real.exp (-(β * a * q ^ 2)) with hZqdef
  set Nq : ℝ := ∫ q : ℝ, a * q ^ 2 * Real.exp (-(β * a * q ^ 2)) with hNqdef
  have hZq_pos : 0 < Zq := by
    rw [hZqdef]
    have hfun : (fun q : ℝ => Real.exp (-(β * a * q ^ 2))) =
        fun q : ℝ => Real.exp (-(β * a) * q ^ 2) := by
      funext q; exact exp_neg_mul_eq_exp
    rw [hfun]
    exact gaussianZ_pos hb
  have hden : (∫ z : α × ℝ,
      Real.exp (-(β * singleModeHamiltonian H0 a z)) ∂(μ.prod (volume : Measure ℝ))) =
      Z0 * Zq := by
    have hfun : (fun z : α × ℝ => Real.exp (-(β * singleModeHamiltonian H0 a z))) =
        fun z : α × ℝ => Real.exp (-(β * H0 z.1)) * Real.exp (-(β * a * z.2 ^ 2)) := by
      funext z
      unfold singleModeHamiltonian
      rw [show -(β * (H0 z.1 + a * z.2 ^ 2)) =
        -(β * H0 z.1) + -(β * a * z.2 ^ 2) by ring]
      exact Real.exp_add _ _
    rw [hfun]
    exact integral_prod_mul (fun z' : α => Real.exp (-(β * H0 z')))
      (fun q : ℝ => Real.exp (-(β * a * q ^ 2)))
  have hnum : (∫ z : α × ℝ, quadraticEnergyContribution a z *
      Real.exp (-(β * singleModeHamiltonian H0 a z)) ∂(μ.prod (volume : Measure ℝ))) =
      Z0 * Nq := by
    have hfun : (fun z : α × ℝ => quadraticEnergyContribution a z *
        Real.exp (-(β * singleModeHamiltonian H0 a z))) =
        fun z : α × ℝ => Real.exp (-(β * H0 z.1)) *
          (a * z.2 ^ 2 * Real.exp (-(β * a * z.2 ^ 2))) := by
      funext z
      unfold quadraticEnergyContribution singleModeHamiltonian
      rw [show -(β * (H0 z.1 + a * z.2 ^ 2)) =
        -(β * H0 z.1) + -(β * a * z.2 ^ 2) by ring]
      rw [Real.exp_add]
      ring
    rw [hfun]
    exact integral_prod_mul (fun z' : α => Real.exp (-(β * H0 z')))
      (fun q : ℝ => a * q ^ 2 * Real.exp (-(β * a * q ^ 2)))
  unfold canonicalExpectation canonicalExpectationOn canonicalPartitionOn
  change (∫ z : α × ℝ, quadraticEnergyContribution a z *
      Real.exp (-(β * singleModeHamiltonian H0 a z)) ∂(μ.prod (volume : Measure ℝ))) /
      (∫ z : α × ℝ, Real.exp (-(β * singleModeHamiltonian H0 a z))
        ∂(μ.prod (volume : Measure ℝ))) = kB * T / 2
  rw [hnum, hden]
  have hratio : Nq / Zq = kB * T / 2 := by
    rw [hNqdef, hZqdef, hβdef]
    exact gaussian_quadratic_equipartition hkB hT ha
  rw [← hratio]
  field_simp [hZ0, ne_of_gt hZq_pos]

/-! ## Multiple independent quadratic modes -/

lemma exp_neg_sum_eq_prod_exp {N : ℕ} (a : Fin N → ℝ) (β : ℝ) (q : Fin N → ℝ) :
    Real.exp (-(β * ∑ i, a i * q i ^ 2)) =
      ∏ i, Real.exp (-(β * a i * q i ^ 2)) := by
  have hsum : -(β * ∑ i, a i * q i ^ 2) =
      ∑ i, -(β * a i * q i ^ 2) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  simpa using (Real.exp_sum (Finset.univ : Finset (Fin N))
    (fun i => -(β * a i * q i ^ 2)))

lemma integral_exp_neg_sum_sq {N : ℕ} (a : Fin N → ℝ) {β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, 0 < a i) :
    ∫ q : Fin N → ℝ, Real.exp (-(β * ∑ i, a i * q i ^ 2))
        ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) =
      ∏ i, Real.sqrt (Real.pi / (β * a i)) := by
  have hfun : (fun q : Fin N → ℝ => Real.exp (-(β * ∑ i, a i * q i ^ 2))) =
      fun q : Fin N → ℝ => ∏ i, Real.exp (-(β * a i * q i ^ 2)) := by
    funext q
    exact exp_neg_sum_eq_prod_exp a β q
  rw [hfun]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (i : Fin N) (x : ℝ) => Real.exp (-(β * a i * x ^ 2)))
    (μ := fun _ : Fin N => (volume : Measure ℝ))]
  apply Finset.prod_congr rfl
  intro i hi
  have hb : 0 < β * a i := mul_pos hβ (ha i)
  have hexp : (fun x : ℝ => Real.exp (-(β * a i * x ^ 2))) =
      fun x : ℝ => Real.exp (-(β * a i) * x ^ 2) := by
    funext x
    rw [show -(β * a i * x ^ 2) = -(β * a i) * x ^ 2 by ring]
  rw [hexp, gaussian_integral_formula (β * a i)]

lemma coord_term_eq_prod {N : ℕ} (a : Fin N → ℝ) (β : ℝ) (j : Fin N) (q : Fin N → ℝ) :
    (a j * q j ^ 2) * Real.exp (-(β * ∑ i, a i * q i ^ 2)) =
      ∏ i, (if i = j then a j * q i ^ 2 * Real.exp (-(β * a j * q i ^ 2))
        else Real.exp (-(β * a i * q i ^ 2))) := by
  rw [exp_neg_sum_eq_prod_exp a β q]
  have hsplit_f : (∏ i, (if i = j then a j * q i ^ 2 * Real.exp (-(β * a j * q i ^ 2))
        else Real.exp (-(β * a i * q i ^ 2)))) =
      (a j * q j ^ 2 * Real.exp (-(β * a j * q j ^ 2))) *
        ∏ i ∈ Finset.univ.erase j, Real.exp (-(β * a i * q i ^ 2)) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => if i = j then a j * q i ^ 2 * Real.exp (-(β * a j * q i ^ 2))
        else Real.exp (-(β * a i * q i ^ 2))) (Finset.mem_univ j)]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hne]
  have hsplit_Z : (∏ i, Real.exp (-(β * a i * q i ^ 2))) =
      Real.exp (-(β * a j * q j ^ 2)) *
        ∏ i ∈ Finset.univ.erase j, Real.exp (-(β * a i * q i ^ 2)) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => Real.exp (-(β * a i * q i ^ 2))) (Finset.mem_univ j)]
  rw [hsplit_f, hsplit_Z]
  ring

lemma integrable_coordinate_term {N : ℕ} (a : Fin N → ℝ) {β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, 0 < a i) (j : Fin N) :
    Integrable (fun q : Fin N → ℝ =>
      (a j * q j ^ 2) * Real.exp (-(β * ∑ i, a i * q i ^ 2)))
      (Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) := by
  let f : (i : Fin N) → ℝ → ℝ := fun i x =>
    if i = j then a j * x ^ 2 * Real.exp (-(β * a j * x ^ 2))
    else Real.exp (-(β * a i * x ^ 2))
  have hf : ∀ i, Integrable (f i) volume := by
    intro i
    change Integrable (fun x : ℝ => f i x) volume
    by_cases hij : i = j
    · subst hij
      have hb : 0 < β * a i := mul_pos hβ (ha i)
      have h0 := (integrable_sq_exp_neg_mul_sq hb).const_mul (a i)
      have h0' : Integrable (fun x : ℝ => a i * x ^ 2 * Real.exp (-(β * a i) * x ^ 2)) volume := by
        have hfun : (fun x : ℝ => a i * x ^ 2 * Real.exp (-(β * a i) * x ^ 2)) =
            fun x : ℝ => a i * (x ^ 2 * Real.exp (-(β * a i) * x ^ 2)) := by
          funext x; ring
        rw [hfun]
        exact h0
      refine h0'.congr (Eventually.of_forall fun x => ?_)
      simp only [f, ite_true]
      rw [show -(β * a i * x ^ 2) = -(β * a i) * x ^ 2 by ring]
    · have hb : 0 < β * a i := mul_pos hβ (ha i)
      have h0 : Integrable (fun x : ℝ => Real.exp (-(β * a i) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq hb
      refine h0.congr (Eventually.of_forall fun x => ?_)
      simp only [f, ite_eq_right hij]
      rw [show -(β * a i * x ^ 2) = -(β * a i) * x ^ 2 by ring]
  have hint := MeasureTheory.Integrable.fintype_prod hf
  refine hint.congr ?_
  filter_upwards with q
  rw [coord_term_eq_prod a β j q]

lemma integral_coordinate_term {N : ℕ} (a : Fin N → ℝ) {β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, 0 < a i) (j : Fin N) :
    ∫ q : Fin N → ℝ, (a j * q j ^ 2) * Real.exp (-(β * ∑ i, a i * q i ^ 2))
        ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) =
      (1 / (2 * β)) * ∏ i, Real.sqrt (Real.pi / (β * a i)) := by
  let f : (i : Fin N) → ℝ → ℝ := fun i x =>
    if i = j then a j * x ^ 2 * Real.exp (-(β * a j * x ^ 2))
    else Real.exp (-(β * a i * x ^ 2))
  have hrewrite : ∀ q : Fin N → ℝ,
      (a j * q j ^ 2) * Real.exp (-(β * ∑ i, a i * q i ^ 2)) =
        ∏ i, f i (q i) := by
    intro q
    have := coord_term_eq_prod a β j q
    simpa [f] using this
  have hint : (∫ q : Fin N → ℝ, (a j * q j ^ 2) * Real.exp (-(β * ∑ i, a i * q i ^ 2))
        ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))) =
      ∫ q : Fin N → ℝ, ∏ i, f i (q i)
        ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) := by
    apply integral_congr_ae
    filter_upwards with q
    exact hrewrite q
  rw [hint]
  rw [MeasureTheory.integral_fintype_prod_eq_prod f
    (μ := fun _ : Fin N => (volume : Measure ℝ))]
  have hZj_eq : ∀ i, ∫ x : ℝ, Real.exp (-(β * a i * x ^ 2)) =
      Real.sqrt (Real.pi / (β * a i)) := by
    intro i
    have hexp : (fun x : ℝ => Real.exp (-(β * a i * x ^ 2))) =
        fun x : ℝ => Real.exp (-(β * a i) * x ^ 2) := by
      funext x
      rw [show -(β * a i * x ^ 2) = -(β * a i) * x ^ 2 by ring]
    rw [hexp, gaussian_integral_formula (β * a i)]
  have hZ_ne : ∀ i, ∫ x : ℝ, Real.exp (-(β * a i * x ^ 2)) ≠ 0 := by
    intro i
    have hb : 0 < β * a i := mul_pos hβ (ha i)
    rw [hZj_eq i]
    exact ne_of_gt (Real.sqrt_pos.2 (div_pos Real.pi_pos hb))
  have hfj : ∫ x : ℝ, f j x =
      (1 / (2 * β)) * Real.sqrt (Real.pi / (β * a j)) := by
    have hratio := gaussian_quadratic_mean hβ (ha j)
    have hZne : (∫ x : ℝ, Real.exp (-(β * a j * x ^ 2))) ≠ 0 := hZ_ne j
    have hratio' : (∫ x : ℝ, a j * x ^ 2 * Real.exp (-(β * a j * x ^ 2))) =
        (1 / (2 * β)) * ∫ x : ℝ, Real.exp (-(β * a j * x ^ 2)) := by
      rw [div_eq_iff hZne] at hratio
      exact hratio
    have hfj_eq : (fun x : ℝ => f j x) =
        fun x : ℝ => a j * x ^ 2 * Real.exp (-(β * a j * x ^ 2)) := by
      funext x
      simp [f]
    rw [hfj_eq, hratio', hZj_eq j]
  have hprod_split : (∏ i, ∫ x : ℝ, f i x) =
      (∫ x : ℝ, f j x) * ∏ i ∈ Finset.univ.erase j, ∫ x : ℝ, f i x := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ∫ x : ℝ, f i x) (Finset.mem_univ j)]
  have herase : (∏ i ∈ Finset.univ.erase j, ∫ x : ℝ, f i x) =
      ∏ i ∈ Finset.univ.erase j, Real.sqrt (Real.pi / (β * a i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hfi : (fun x : ℝ => f i x) = fun x : ℝ => Real.exp (-(β * a i * x ^ 2)) := by
      funext x
      simp [f, hne]
    rw [hfi, hZj_eq i]
  have hZsplit : (∏ i, Real.sqrt (Real.pi / (β * a i))) =
      Real.sqrt (Real.pi / (β * a j)) *
        ∏ i ∈ Finset.univ.erase j, Real.sqrt (Real.pi / (β * a i)) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => Real.sqrt (Real.pi / (β * a i))) (Finset.mem_univ j)]
  rw [hprod_split, herase, hfj, hZsplit]
  ring

lemma integral_sum_sq_mul_exp_neg_sum_sq {N : ℕ} (a : Fin N → ℝ) {β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, 0 < a i) :
    ∫ q : Fin N → ℝ, (∑ i, a i * q i ^ 2) * Real.exp (-(β * ∑ i, a i * q i ^ 2))
        ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) =
      (N : ℝ) * (1 / (2 * β)) * ∏ i, Real.sqrt (Real.pi / (β * a i)) := by
  have hfun : (fun q : Fin N → ℝ => (∑ i, a i * q i ^ 2) *
        Real.exp (-(β * ∑ i, a i * q i ^ 2))) =
      fun q : Fin N → ℝ => ∑ i : Fin N,
        (a i * q i ^ 2) * Real.exp (-(β * ∑ j, a j * q j ^ 2)) := by
    funext q
    rw [Finset.sum_mul]
  rw [hfun]
  rw [integral_finsetSum Finset.univ
    (fun i _ => integrable_coordinate_term a hβ ha i)]
  have hsum : (∑ i : Fin N,
        ∫ q : Fin N → ℝ, (a i * q i ^ 2) * Real.exp (-(β * ∑ j, a j * q j ^ 2))
          ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))) =
      ∑ _i : Fin N, (1 / (2 * β)) * ∏ j, Real.sqrt (Real.pi / (β * a j)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_coordinate_term a hβ ha i
  rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  ring

lemma multiZ_pos {N : ℕ} (a : Fin N → ℝ) {β : ℝ} (hβ : 0 < β)
    (ha : ∀ i, 0 < a i) :
    0 < ∏ i, Real.sqrt (Real.pi / (β * a i)) := by
  apply Finset.prod_pos
  intro i hi
  exact Real.sqrt_pos.2 (div_pos Real.pi_pos (mul_pos hβ (ha i)))

/-- For `N` independent unconstrained quadratic modes with positive
    coefficients `a i > 0`, the canonical expectation of the quadratic part is
    `⟨∑ i, a i q_i²⟩ = N k_B T / 2`.
    `N` 个独立无约束二次模式的正则能量均分主定理。 -/
theorem equipartition_sum_modes
    {α : Type*} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) [SFinite μ] (H0 : α → ℝ) (a : Fin N → ℝ) {kB T : ℝ}
    (ha : ∀ i, 0 < a i) (hkB : 0 < kB) (hT : 0 < T)
    (hZ0 : (∫ z' : α, Real.exp (-(inverseTemperature kB T * H0 z')) ∂μ) ≠ 0) :
    multiCanonicalExpectation μ (inverseTemperature kB T)
        (multiModeHamiltonian H0 a) (multiModeQuadraticEnergy a) =
      (N : ℝ) * kB * T / 2 := by
  set β := inverseTemperature kB T with hβdef
  have hβ : 0 < β := inverseTemperature_pos hkB hT
  set Z0 : ℝ := ∫ z' : α, Real.exp (-(β * H0 z')) ∂μ with hZ0def
  set ZN : ℝ := ∫ q : Fin N → ℝ,
    Real.exp (-(β * ∑ i, a i * q i ^ 2))
      ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) with hZNdef
  set Nsum : ℝ := ∫ q : Fin N → ℝ,
    (∑ i, a i * q i ^ 2) * Real.exp (-(β * ∑ i, a i * q i ^ 2))
      ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) with hNsumdef
  have hZN_eq : ZN = ∏ i, Real.sqrt (Real.pi / (β * a i)) := by
    rw [hZNdef]
    exact integral_exp_neg_sum_sq a hβ ha
  have hZN_pos : 0 < ZN := by
    rw [hZN_eq]
    exact multiZ_pos a hβ ha
  have hNsum_eq : Nsum = (N : ℝ) * (1 / (2 * β)) * ZN := by
    rw [hNsumdef, hZN_eq]
    exact integral_sum_sq_mul_exp_neg_sum_sq a hβ ha
  have hden : (∫ z : α × (Fin N → ℝ),
      Real.exp (-(β * multiModeHamiltonian H0 a z))
        ∂(μ.prod (Measure.pi (fun _ : Fin N => (volume : Measure ℝ))))) =
      Z0 * ZN := by
    have hfun : (fun z : α × (Fin N → ℝ) =>
        Real.exp (-(β * multiModeHamiltonian H0 a z))) =
        fun z : α × (Fin N → ℝ) =>
          Real.exp (-(β * H0 z.1)) *
            Real.exp (-(β * ∑ i, a i * z.2 i ^ 2)) := by
      funext z
      unfold multiModeHamiltonian
      rw [show -(β * (H0 z.1 + ∑ i, a i * z.2 i ^ 2)) =
        -(β * H0 z.1) + -(β * ∑ i, a i * z.2 i ^ 2) by ring]
      exact Real.exp_add _ _
    rw [hfun]
    exact integral_prod_mul (fun z' : α => Real.exp (-(β * H0 z')))
      (fun q : Fin N → ℝ => Real.exp (-(β * ∑ i, a i * q i ^ 2)))
  have hnum : (∫ z : α × (Fin N → ℝ),
      multiModeQuadraticEnergy a z *
        Real.exp (-(β * multiModeHamiltonian H0 a z))
        ∂(μ.prod (Measure.pi (fun _ : Fin N => (volume : Measure ℝ))))) =
      Z0 * Nsum := by
    have hfun : (fun z : α × (Fin N → ℝ) =>
        multiModeQuadraticEnergy a z * Real.exp (-(β * multiModeHamiltonian H0 a z))) =
        fun z : α × (Fin N → ℝ) =>
          Real.exp (-(β * H0 z.1)) *
            ((∑ i, a i * z.2 i ^ 2) * Real.exp (-(β * ∑ i, a i * z.2 i ^ 2))) := by
      funext z
      unfold multiModeQuadraticEnergy multiModeHamiltonian
      rw [show -(β * (H0 z.1 + ∑ i, a i * z.2 i ^ 2)) =
        -(β * H0 z.1) + -(β * ∑ i, a i * z.2 i ^ 2) by ring]
      rw [Real.exp_add]
      ring
    rw [hfun]
    exact integral_prod_mul (fun z' : α => Real.exp (-(β * H0 z')))
      (fun q : Fin N → ℝ => (∑ i, a i * q i ^ 2) *
        Real.exp (-(β * ∑ i, a i * q i ^ 2)))
  unfold multiCanonicalExpectation canonicalExpectationOn canonicalPartitionOn
  change (∫ z : α × (Fin N → ℝ), multiModeQuadraticEnergy a z *
      Real.exp (-(β * multiModeHamiltonian H0 a z))
        ∂(μ.prod (Measure.pi (fun _ : Fin N => (volume : Measure ℝ))))) /
    (∫ z : α × (Fin N → ℝ),
      Real.exp (-(β * multiModeHamiltonian H0 a z))
        ∂(μ.prod (Measure.pi (fun _ : Fin N => (volume : Measure ℝ))))) =
    (N : ℝ) * kB * T / 2
  rw [hnum, hden]
  have hratio : Nsum / ZN = (N : ℝ) * (1 / (2 * β)) := by
    rw [hNsum_eq]
    field_simp [ne_of_gt hZN_pos]
  have hbeta_eq : (N : ℝ) * (1 / (2 * β)) = (N : ℝ) * kB * T / 2 := by
    rw [hβdef]
    unfold inverseTemperature
    have hkT : kB * T ≠ 0 := by positivity
    field_simp [hkT]
  calc
    Z0 * Nsum / (Z0 * ZN) = Nsum / ZN := by
      field_simp [hZ0, ne_of_gt hZN_pos]
    _ = (N : ℝ) * (1 / (2 * β)) := hratio
    _ = (N : ℝ) * kB * T / 2 := hbeta_eq

/-! ## Molar internal energy and heat capacity -/

/-- Molar quadratic internal energy equals `N R T / 2`, using the kernel
    relation `R = N_A k_B`.
    利用 kernel 关系 `R = N_A k_B`，摩尔二次内能等于 `N R T / 2`。 -/
theorem molar_quadratic_internal_energy_eq (C : PhysicalConstants)
    (N : ℕ) (T : ℝ) :
    molarQuadraticInternalEnergy C N T = (N : ℝ) * C.R * T / 2 := by
  unfold molarQuadraticInternalEnergy microscopicQuadraticEnergy
  rw [C.R_eq]
  ring

/-- Molar heat capacity at constant volume of `N` active quadratic modes per
    molecule equals `C_V = N R / 2`, obtained as the temperature derivative of
    `U_m(T) = N R T / 2`.
    每个分子 `N` 个活跃二次模式的定容摩尔热容 `C_V = N R / 2`。 -/
theorem molar_heat_capacity_equipartition (C : PhysicalConstants)
    (N : ℕ) (T : ℝ) :
    molarHeatCapacityCV C N T = (N : ℝ) * C.R / 2 := by
  unfold molarHeatCapacityCV
  have hlin : (fun τ : ℝ => molarQuadraticInternalEnergy C N τ) =
      fun τ : ℝ => (N : ℝ) * C.R * τ / 2 := by
    funext τ
    exact molar_quadratic_internal_energy_eq C N τ
  rw [hlin]
  have h1 : HasDerivAt (fun τ : ℝ => (N : ℝ) * C.R * τ) ((N : ℝ) * C.R) T := by
    simpa using (hasDerivAt_id T).const_mul ((N : ℝ) * C.R)
  have h2 : HasDerivAt (fun τ : ℝ => (N : ℝ) * C.R * τ / 2)
      ((N : ℝ) * C.R / 2) T := by
    simpa using h1.div_const 2
  exact h2.deriv

end EQUIPART
