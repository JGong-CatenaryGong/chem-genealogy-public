/-
  Theory TH-000121 — van der Waals Equation and Critical-Point Constants
  Proof core.

  The derivative of `p = R T / (V_m - b) - a / V_m^2` with respect to `V_m`
  at fixed `T` is `-(R T)/(V_m - b)^2 + 2 a / V_m^3`, and its second
  derivative is `2 R T/(V_m - b)^3 - 6 a / V_m^4`.  At a critical point both
  vanish.  Clearing denominators and eliminating `R T` gives `2 V_m = 3
  (V_m - b)`, hence `V_m = 3 b`; substituting back gives
  `R T = 8 a / (27 b)`, hence `T = 8 a / (27 R b)`.  Substitution into the
  equation of state gives `p = a / (27 b^2)`, and therefore
  `Z = p V_m / (R T) = 3/8`.

  All algebra is done over the reals under the explicit hypotheses `a > 0`,
  `b > 0`, `V_m > b`, and `R > 0` (the last supplied by
  `PhysicalConstants.R_pos`).  No Maxwell construction and no claim about real
  fluids is used.

  理论卡 TH-000121 —— van der Waals状态方程与临界点常数，证明核心。

  定温下 `p = R T / (V_m - b) - a / V_m^2` 对 `V_m` 的一阶导数为
  `-(R T)/(V_m - b)^2 + 2 a / V_m^3`，二阶导数为
  `2 R T/(V_m - b)^3 - 6 a / V_m^4`。在临界点两者均为零。通分并消去 `R T`
  得到 `2 V_m = 3 (V_m - b)`，故 `V_m = 3 b`；代回得 `R T = 8 a / (27 b)`，
  即 `T = 8 a / (27 R b)`。再代入状态方程得 `p = a / (27 b^2)`，因此
  `Z = p V_m / (R T) = 3/8`。

  全部代数在实数上完成，显式假设为 `a > 0`、`b > 0`、`V_m > b` 与 `R > 0`
  （后者由 `PhysicalConstants.R_pos` 提供）。证明不使用 Maxwell 构造，也不对
  真实流体作任何断言。
-/
import Definitions
import Mathlib.Tactic.NormNum

noncomputable section

namespace VDW

open ChemLean.Kernel Filter
open scoped Topology

/-! ## Derivatives of the van der Waals pressure
    van der Waals 压力的导数 -/

/-- The first derivative of `p = R T/(V_m - b) - a/V_m^2` is
`-(R T)/(V_m - b)^2 + 2 a/V_m^3`.

`p = R T/(V_m - b) - a/V_m^2` 的一阶导数为
`-(R T)/(V_m - b)^2 + 2 a/V_m^3`。 -/
lemma hasDerivAt_vdWPressure (C : PhysicalConstants) (a b T V : ℝ)
    (hV : V ≠ b) (h0 : V ≠ 0) :
    HasDerivAt (fun x => vdWPressure C a b T x)
      (vdWPressureDeriv C a b T V) V := by
  unfold vdWPressure vdWPressureDeriv
  simp only [div_eq_mul_inv]
  have hsub : HasDerivAt (fun x : ℝ => x - b) 1 V := by
    simpa using (hasDerivAt_id (x := V)).sub_const b
  have h1 := (hasDerivAt_const (x := V) (c := C.R * T)).mul
    (hsub.inv (sub_ne_zero.mpr hV))
  have h2 := (hasDerivAt_const (x := V) (c := a)).mul
    ((hasDerivAt_pow 2 V).inv (pow_ne_zero 2 h0))
  convert h1.sub h2 using 1
  field_simp
  ring

/-- The derivative of the first-derivative formula is
`2 R T/(V_m - b)^3 - 6 a/V_m^4`.

一阶导数公式的导数为 `2 R T/(V_m - b)^3 - 6 a/V_m^4`。 -/
lemma hasDerivAt_vdWPressureDeriv (C : PhysicalConstants) (a b T V : ℝ)
    (hV : V ≠ b) (h0 : V ≠ 0) :
    HasDerivAt (fun x => vdWPressureDeriv C a b T x)
      (vdWPressureSecondDeriv C a b T V) V := by
  unfold vdWPressureDeriv vdWPressureSecondDeriv
  simp only [div_eq_mul_inv]
  have hsub : HasDerivAt (fun x : ℝ => x - b) 1 V := by
    simpa using (hasDerivAt_id (x := V)).sub_const b
  have hsq : HasDerivAt (fun x : ℝ => (x - b) ^ 2) (2 * (V - b) ^ (2 - 1) * 1) V :=
    hsub.pow 2
  have h1 := (hasDerivAt_const (x := V) (c := -(C.R * T))).mul
    (hsq.inv (pow_ne_zero 2 (sub_ne_zero.mpr hV)))
  have hcu : HasDerivAt (fun x : ℝ => x ^ 3) (3 * V ^ (3 - 1)) V := hasDerivAt_pow 3 V
  have h2 := (hasDerivAt_const (x := V) (c := (2 * a))).mul
    (hcu.inv (pow_ne_zero 3 h0))
  convert h1.add h2 using 1
  · funext x
    simp
  · field_simp
    ring

/-- The derivative of the van der Waals pressure equals the explicit formula
`vdWPressureDeriv`.

van der Waals 压力的导数等于显式公式 `vdWPressureDeriv`。 -/
lemma deriv_vdWPressure (C : PhysicalConstants) (a b T V : ℝ)
    (hV : V ≠ b) (h0 : V ≠ 0) :
    deriv (fun x => vdWPressure C a b T x) V = vdWPressureDeriv C a b T V :=
  (hasDerivAt_vdWPressure C a b T V hV h0).deriv

/-- The second derivative of the van der Waals pressure equals the explicit
formula `vdWPressureSecondDeriv` away from `V_m = b` and `V_m = 0`.

在 `V_m ≠ b` 且 `V_m ≠ 0` 处，van der Waals 压力的二阶导数等于显式公式
`vdWPressureSecondDeriv`。 -/
lemma deriv_deriv_vdWPressure (C : PhysicalConstants) (a b T V : ℝ)
    (hV : V ≠ b) (h0 : V ≠ 0) :
    deriv (deriv (fun x => vdWPressure C a b T x)) V =
      vdWPressureSecondDeriv C a b T V := by
  have hEq : (fun x => deriv (fun y => vdWPressure C a b T y) x) =ᶠ[𝓝 V]
      (fun x => vdWPressureDeriv C a b T x) := by
    filter_upwards [isOpen_ne.mem_nhds hV, isOpen_ne.mem_nhds h0] with x hxb hx0
    exact (hasDerivAt_vdWPressure C a b T x hxb hx0).deriv
  calc
    deriv (deriv (fun x => vdWPressure C a b T x)) V
        = deriv (fun x => vdWPressureDeriv C a b T x) V := hEq.deriv_eq
    _ = vdWPressureSecondDeriv C a b T V :=
        (hasDerivAt_vdWPressureDeriv C a b T V hV h0).deriv

/-! ## Basic facts about the critical constants
    临界常数的基本事实 -/

/-- The critical volume is positive when `b > 0`.
当 `b > 0` 时临界体积为正。 -/
lemma criticalVolume_pos {b : ℝ} (hb : 0 < b) : 0 < criticalVolume b := by
  unfold criticalVolume
  linarith

/-- The critical volume lies in the physical domain `V_m > b`.
临界体积位于物理域 `V_m > b` 内。 -/
lemma criticalVolume_gt_b {b : ℝ} (hb : 0 < b) : b < criticalVolume b := by
  unfold criticalVolume
  linarith

/-- `V_c ≠ b` when `b > 0`. 当 `b > 0` 时 `V_c ≠ b`。 -/
lemma criticalVolume_ne_b {b : ℝ} (hb : 0 < b) : criticalVolume b ≠ b := by
  have := criticalVolume_gt_b hb
  linarith

/-- `V_c ≠ 0` when `b > 0`. 当 `b > 0` 时 `V_c ≠ 0`。 -/
lemma criticalVolume_ne_zero {b : ℝ} (hb : 0 < b) : criticalVolume b ≠ 0 := by
  have := criticalVolume_pos hb
  linarith

/-- The critical temperature is positive when `a > 0` and `b > 0`.
当 `a > 0`、`b > 0` 时临界温度为正。 -/
lemma criticalTemperature_pos (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : 0 < criticalTemperature C a b := by
  unfold criticalTemperature
  have hR : 0 < C.R := C.R_pos
  positivity

/-- The critical pressure is positive when `a > 0` and `b > 0`.
当 `a > 0`、`b > 0` 时临界压力为正。 -/
lemma criticalPressure_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < criticalPressure a b := by
  unfold criticalPressure
  positivity

/-! ## Vanishing derivatives at the critical constants
    临界常数处导数为零 -/

/-- At `(V_c, T_c)` the first derivative of the pressure vanishes.
在 `(V_c, T_c)` 处压力的一阶导数为零。 -/
lemma vdWPressureDeriv_critical (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    vdWPressureDeriv C a b (criticalTemperature C a b) (criticalVolume b) = 0 := by
  unfold vdWPressureDeriv criticalTemperature criticalVolume
  field_simp [ne_of_gt C.R_pos, ne_of_gt hb]
  ring

/-- At `(V_c, T_c)` the second derivative of the pressure vanishes.
在 `(V_c, T_c)` 处压力的二阶导数为零。 -/
lemma vdWPressureSecondDeriv_critical (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    vdWPressureSecondDeriv C a b (criticalTemperature C a b) (criticalVolume b) = 0 := by
  unfold vdWPressureSecondDeriv criticalTemperature criticalVolume
  field_simp [ne_of_gt C.R_pos, ne_of_gt hb]
  ring

/-- The point `(V_c, T_c)` is a critical point in the sense of
`IsCriticalPoint`: it has positive temperature, lies in `V_m > b`, and both
the first and second derivatives of the pressure vanish.

`(V_c, T_c)` 是 `IsCriticalPoint` 意义下的临界点：温度为正、位于 `V_m > b`，
且压力的一阶与二阶导数都为零。 -/
lemma isCriticalPoint_critical (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsCriticalPoint C a b (criticalTemperature C a b) (criticalVolume b) := by
  refine ⟨criticalTemperature_pos C ha hb, criticalVolume_gt_b hb, ?_, ?_⟩
  · rw [deriv_vdWPressure C a b (criticalTemperature C a b) (criticalVolume b)
      (criticalVolume_ne_b hb) (criticalVolume_ne_zero hb)]
    exact vdWPressureDeriv_critical C ha hb
  · rw [deriv_deriv_vdWPressure C a b (criticalTemperature C a b) (criticalVolume b)
      (criticalVolume_ne_b hb) (criticalVolume_ne_zero hb)]
    exact vdWPressureSecondDeriv_critical C ha hb

/-! ## Solving the critical-point equations
    求解临界点方程 -/

/-- If the first and second derivatives both vanish at a point with `V_m > b`,
then `V_m = 3 b`.

若在 `V_m > b` 处一阶与二阶导数均为零，则 `V_m = 3 b`。 -/
lemma critical_volume_of_stationary_inflection (C : PhysicalConstants) {a b T V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hV : b < V)
    (h1 : vdWPressureDeriv C a b T V = 0)
    (h2 : vdWPressureSecondDeriv C a b T V = 0) :
    V = criticalVolume b := by
  unfold vdWPressureDeriv at h1
  unfold vdWPressureSecondDeriv at h2
  have hVb : V - b ≠ 0 := by linarith
  have hV0 : V ≠ 0 := by linarith
  have h1' : C.R * T * V ^ 3 = 2 * a * (V - b) ^ 2 := by
    field_simp [hVb, hV0] at h1 ⊢
    linarith
  have h2' : 2 * C.R * T * V ^ 4 = 6 * a * (V - b) ^ 3 := by
    field_simp [hVb, hV0] at h2 ⊢
    linarith
  have h2'' : 2 * (C.R * T * V ^ 4) = 6 * a * (V - b) ^ 3 := by
    linarith [h2']
  have h3 : 4 * a * (V - b) ^ 2 * V = 6 * a * (V - b) ^ 3 := by
    calc
      4 * a * (V - b) ^ 2 * V = 2 * (C.R * T * V ^ 3) * V := by
        rw [h1']; ring
      _ = 2 * (C.R * T * V ^ 4) := by ring
      _ = 6 * a * (V - b) ^ 3 := h2''
  have hVb2 : (V - b) ^ 2 ≠ 0 := pow_ne_zero 2 hVb
  have h3' : (4 * a * V) * (V - b) ^ 2 = (6 * a * (V - b)) * (V - b) ^ 2 := by
    calc
      (4 * a * V) * (V - b) ^ 2 = 4 * a * (V - b) ^ 2 * V := by ring
      _ = 6 * a * (V - b) ^ 3 := h3
      _ = (6 * a * (V - b)) * (V - b) ^ 2 := by ring
  have h4 : 4 * a * V = 6 * a * (V - b) := mul_right_cancel₀ hVb2 h3'
  have h5 : 2 * V = 3 * (V - b) := by nlinarith [ha]
  unfold criticalVolume
  linarith

/-- If `V_m = 3 b` and the first derivative vanishes, then
`T = 8 a / (27 R b)`.

若 `V_m = 3 b` 且一阶导数为零，则 `T = 8 a / (27 R b)`。 -/
lemma critical_temperature_of_stationary_inflection (C : PhysicalConstants) {a b T V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hV : b < V)
    (h1 : vdWPressureDeriv C a b T V = 0)
    (hVc : V = criticalVolume b) :
    T = criticalTemperature C a b := by
  unfold vdWPressureDeriv at h1
  have hVb : V - b ≠ 0 := by linarith
  have hV0 : V ≠ 0 := by linarith
  have h1' : C.R * T * V ^ 3 = 2 * a * (V - b) ^ 2 := by
    field_simp [hVb, hV0] at h1 ⊢
    linarith
  unfold criticalVolume at hVc
  subst hVc
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hR0 : C.R ≠ 0 := ne_of_gt C.R_pos
  unfold criticalTemperature
  field_simp [hb0, hR0] at h1' ⊢
  nlinarith [h1']

/-- The value of the pressure at the critical constants is `p_c = a / (27 b^2)`.
在临界常数处压力的值为 `p_c = a / (27 b^2)`。 -/
theorem vdWPressure_at_critical (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    vdWPressure C a b (criticalTemperature C a b) (criticalVolume b) =
      criticalPressure a b := by
  unfold vdWPressure criticalTemperature criticalVolume criticalPressure
  field_simp [ne_of_gt C.R_pos, ne_of_gt hb]
  ring

/-- The critical compressibility factor of the analytic van der Waals equation
is the universal value `3/8`, independent of `a`, `b`, and `R`.

解析 van der Waals 方程的临界压缩因子为普适值 `3/8`，与 `a`、`b`、`R` 无关。 -/
theorem criticalCompressibilityFactor_eq (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    criticalCompressibilityFactor C a b = 3 / 8 := by
  unfold criticalCompressibilityFactor criticalPressure criticalVolume criticalTemperature
  field_simp [ne_of_gt C.R_pos, ne_of_gt hb]

/-! ## Main public results
    主要公开结果 -/

/-- **Critical-point uniqueness.**  For the analytic van der Waals equation
with `a > 0`, `b > 0`, every critical point in the sense of
`IsCriticalPoint` has molar volume `V_c = 3 b` and temperature
`T_c = 8 a / (27 R b)`.

**临界点唯一性。** 对满足 `a > 0`、`b > 0` 的解析 van der Waals 方程，
任何 `IsCriticalPoint` 意义下的临界点都有摩尔体积 `V_c = 3 b` 与温度
`T_c = 8 a / (27 R b)`。 -/
theorem vdw_critical_point_unique (C : PhysicalConstants) {a b T V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hcrit : IsCriticalPoint C a b T V) :
    V = criticalVolume b ∧ T = criticalTemperature C a b := by
  rcases hcrit with ⟨hTpos, hbV, h1, h2⟩
  have hVb : V ≠ b := by linarith
  have hV0 : V ≠ 0 := by linarith
  have h1' : vdWPressureDeriv C a b T V = 0 := by
    rw [← deriv_vdWPressure C a b T V hVb hV0]
    exact h1
  have h2' : vdWPressureSecondDeriv C a b T V = 0 := by
    rw [← deriv_deriv_vdWPressure C a b T V hVb hV0]
    exact h2
  have hVc : V = criticalVolume b :=
    critical_volume_of_stationary_inflection C ha hb hbV h1' h2'
  exact ⟨hVc, critical_temperature_of_stationary_inflection C ha hb hbV h1' hVc⟩

/-- **Existence and values of the critical point.**  At
`V_c = 3 b`, `T_c = 8 a / (27 R b)`, the isotherm has a horizontal inflection
point, the pressure equals `p_c = a / (27 b^2)`, and the compressibility
factor is `Z_c = 3/8`.

**临界点的存在与数值。** 在 `V_c = 3 b`、`T_c = 8 a / (27 R b)` 处，
等温线具有水平拐点，压力等于 `p_c = a / (27 b^2)`，压缩因子为 `Z_c = 3/8`。 -/
theorem vdw_critical_constants (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsCriticalPoint C a b (criticalTemperature C a b) (criticalVolume b) ∧
    vdWPressure C a b (criticalTemperature C a b) (criticalVolume b) = criticalPressure a b ∧
    criticalCompressibilityFactor C a b = 3 / 8 :=
  ⟨isCriticalPoint_critical C ha hb, vdWPressure_at_critical C ha hb,
    criticalCompressibilityFactor_eq C ha hb⟩

/-- **Universal critical compressibility factor.**  For every choice of
`a > 0`, `b > 0`, and positive gas constant in `C`, the analytic van der Waals
equation gives `Z_c = 3/8`.

**普适临界压缩因子。** 对任意 `a > 0`、`b > 0` 以及 `C` 中的正气体常数，
解析 van der Waals 方程都给出 `Z_c = 3/8`。 -/
theorem vdw_critical_compressibility_factor (C : PhysicalConstants) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    criticalCompressibilityFactor C a b = 3 / 8 :=
  criticalCompressibilityFactor_eq C ha hb

/-- **Equivalence of the product and pressure forms.**  Away from `V_m = b`,
the product equation `(p + a/V_m^2)(V_m-b) = R T` is equivalent to
`p = R T/(V_m-b) - a/V_m^2`.

**乘积形式与压力形式的等价。** 在 `V_m ≠ b` 处，乘积方程
`(p + a/V_m^2)(V_m-b) = R T` 等价于 `p = R T/(V_m-b) - a/V_m^2`。 -/
theorem vdWEquation_iff_pressure (C : PhysicalConstants) (a b p T V : ℝ)
    (hV : V ≠ b) :
    vdWEquation C a b p T V ↔ p = vdWPressure C a b T V := by
  unfold vdWEquation vdWPressure
  constructor
  · intro h
    have h' : p + a / V ^ 2 = C.R * T / (V - b) := by
      rw [eq_div_iff (sub_ne_zero.mpr hV)]
      exact h
    linarith
  · intro h
    rw [h]
    field_simp [hV]
    ring

end VDW
