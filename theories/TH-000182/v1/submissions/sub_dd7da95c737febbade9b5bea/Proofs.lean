/-
  Kelvin Curvature Equation for Equilibrium Vapor Pressure — proofs.

  【中文】本文件证明 `Statements.lean` 中的全部命题。主定理
  `Kelvin.kelvin_equation` 由三部分组成：对数关系
  `log(p/p∞) = 2γVm/(rRT)`、指数形式 `p = p∞ exp(2γVm/(rRT))` 与升压
  `p∞ < p`。证明只使用 `Definitions.lean` 中的本构定义与初等实分析
  （`Real.log`、`Real.exp` 的单调性与连续性），不引入任何额外公理。

  【English】This file proves every proposition stated in `Statements.lean`.
  The main theorem `Kelvin.kelvin_equation` has three parts: the logarithmic
  relation `log(p/p∞) = 2γVm/(rRT)`, the exponential form
  `p = p∞ exp(2γVm/(rRT))`, and the pressure elevation `p∞ < p`. The proofs use
  only the constitutive definitions in `Definitions.lean` and elementary real
  analysis (monotonicity and continuity of `Real.log` and `Real.exp`), with no
  additional axioms.
-/
import Statements

namespace Kelvin

open ChemLean.Kernel Filter

noncomputable section

/-! ### Elementary positivity / 初等正性 -/

/-- 【中文】Kelvin 指数为正：`r > 0` 时 `2γVm/(rRT) > 0`。
[English] The Kelvin exponent is positive: `2γVm/(rRT) > 0` for `r > 0`. -/
theorem kelvinExponent_pos (M : KelvinModel) {r : ℝ} (hr : 0 < r) :
    0 < kelvinExponent M r := by
  unfold kelvinExponent
  exact div_pos (mul_pos (mul_pos two_pos M.gamma_pos) M.Vm_pos)
    (mul_pos (mul_pos hr M.constants.R_pos) M.T_pos)

/-- 【中文】有符号曲率指数为正：`κ > 0` 时 `γVmκ/(RT) > 0`。
[English] The signed-curvature exponent is positive: `γVmκ/(RT) > 0` for
`κ > 0`. -/
theorem kelvinExponentKappa_pos (M : KelvinModel) {kappa : ℝ} (hκ : 0 < kappa) :
    0 < kelvinExponentKappa M kappa := by
  unfold kelvinExponentKappa
  exact div_pos (mul_pos (mul_pos M.gamma_pos M.Vm_pos) hκ)
    (mul_pos M.constants.R_pos M.T_pos)

/-- 【中文】有符号曲率指数为负：`κ < 0` 时 `γVmκ/(RT) < 0`。
[English] The signed-curvature exponent is negative: `γVmκ/(RT) < 0` for
`κ < 0`. -/
theorem kelvinExponentKappa_neg (M : KelvinModel) {kappa : ℝ} (hκ : kappa < 0) :
    kelvinExponentKappa M kappa < 0 := by
  have hcoef : 0 < M.gamma * M.Vm / (M.constants.R * M.T) :=
    div_pos (mul_pos M.gamma_pos M.Vm_pos) (mul_pos M.constants.R_pos M.T_pos)
  have hmul : (M.gamma * M.Vm / (M.constants.R * M.T)) * kappa < 0 :=
    mul_neg_of_pos_of_neg hcoef hκ
  unfold kelvinExponentKappa
  calc M.gamma * M.Vm * kappa / (M.constants.R * M.T)
      = (M.gamma * M.Vm / (M.constants.R * M.T)) * kappa := by
        field_simp
    _ < 0 := hmul

/-! ### Planar reference state / 平面参考态 -/

/-- 【中文】`p∞` 处液相化学势等于 `μ0`。
[English] The liquid chemical potential at `p∞` equals `μ0`. -/
theorem mu_liquid_planar (M : KelvinModel) :
    chemicalPotentialLiquid M M.pInf = M.mu0 := by
  unfold chemicalPotentialLiquid
  simp

/-- 【中文】`p∞` 处气相化学势等于 `μ0`。
[English] The vapor chemical potential at `p∞` equals `μ0`. -/
theorem mu_vapor_planar (M : KelvinModel) :
    chemicalPotentialVapor M M.pInf = M.mu0 := by
  unfold chemicalPotentialVapor
  rw [div_self (ne_of_gt M.pInf_pos), Real.log_one, mul_zero, add_zero]

/-- 【中文】平面共存命题。
[English] The planar coexistence statement. -/
theorem planar_coexistence : KelvinPlanarStatement := by
  intro M
  rw [mu_vapor_planar M, mu_liquid_planar M]

/-! ### Logarithmic relation / 对数关系 -/

/-- 【中文】**对数关系**：等温化学势相等推出
`log(p/p∞) = 2γVm/(rRT)`。证明把液相压力的 Laplace 增量
`2γ/r` 代入线性化学势，再除以 `RT`。
[English] **Logarithmic relation**: isothermal equality of chemical potentials
yields `log(p/p∞) = 2γVm/(rRT)`. The proof inserts the Laplace pressure
increment `2γ/r` into the linear chemical potential and divides by `RT`. -/
theorem log_relation (M : KelvinModel) {r p : ℝ} (hr : 0 < r) (_hp : 0 < p)
    (heq : DropletEquilibrium M r p) :
    Real.log (p / M.pInf) = kelvinExponent M r := by
  have hRT : 0 < M.constants.R * M.T := M.RT_pos
  have hmain :
      M.constants.R * M.T * Real.log (p / M.pInf) = M.Vm * (2 * M.gamma / r) := by
    have h := heq
    unfold DropletEquilibrium chemicalPotentialVapor chemicalPotentialLiquid
      dropletLiquidPressure laplacePressure at h
    have hsub : M.pInf + 2 * M.gamma / r - M.pInf = 2 * M.gamma / r := by ring
    rw [hsub] at h
    linarith
  have hlog :
      Real.log (p / M.pInf) = M.Vm * (2 * M.gamma / r) / (M.constants.R * M.T) := by
    rw [eq_div_iff (ne_of_gt hRT)]
    rw [mul_comm (Real.log (p / M.pInf)) (M.constants.R * M.T)]
    exact hmain
  rw [hlog]
  unfold kelvinExponent
  field_simp [ne_of_gt hr, ne_of_gt hRT]

/-- 【中文】对数关系命题。
[English] The logarithmic-relation statement. -/
theorem kelvin_log_relation : KelvinLogStatement := by
  intro M r p hr hp heq
  exact log_relation M hr hp heq

/-! ### Exponential form and pressure elevation / 指数形式与升压 -/

/-- 【中文】指数形式：平衡蒸气压等于 `p∞ exp(2γVm/(rRT))`。
[English] Exponential form: the equilibrium vapor pressure equals
`p∞ exp(2γVm/(rRT))`. -/
theorem pressure_eq (M : KelvinModel) {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (heq : DropletEquilibrium M r p) :
    p = kelvinPressure M r := by
  have hlog := log_relation M hr hp heq
  have hpos : 0 < p / M.pInf := div_pos hp M.pInf_pos
  have hexp : Real.exp (kelvinExponent M r) = p / M.pInf := by
    rw [← hlog]
    exact Real.exp_log hpos
  unfold kelvinPressure
  rw [hexp]
  field_simp [ne_of_gt M.pInf_pos]

/-- 【中文】指数形式命题。
[English] The exponential-form statement. -/
theorem kelvin_pressure_form : KelvinPressureStatement := by
  intro M r p hr hp heq
  exact pressure_eq M hr hp heq

/-- 【中文】凸液面升压：`p∞ < p`。
[English] Convex-surface pressure elevation: `p∞ < p`. -/
theorem pressure_gt (M : KelvinModel) {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (heq : DropletEquilibrium M r p) :
    M.pInf < p := by
  have hlog := log_relation M hr hp heq
  have hc : 0 < kelvinExponent M r := kelvinExponent_pos M hr
  have hexp1 : 1 < Real.exp (kelvinExponent M r) := Real.one_lt_exp_iff.mpr hc
  have hratio : 1 < p / M.pInf := by
    have hexp : Real.exp (kelvinExponent M r) = p / M.pInf := by
      rw [← hlog]
      exact Real.exp_log (div_pos hp M.pInf_pos)
    linarith
  calc M.pInf = M.pInf * 1 := (mul_one M.pInf).symm
    _ < M.pInf * (p / M.pInf) := mul_lt_mul_of_pos_left hratio M.pInf_pos
    _ = p := by field_simp [ne_of_gt M.pInf_pos]

/-- 【中文】升压命题。
[English] The pressure-elevation statement. -/
theorem kelvin_pressure_gt : KelvinPressureGtStatement := by
  intro M r p hr hp heq
  exact pressure_gt M hr hp heq

/-- 【中文】**主定理**：凸球滴的 Kelvin 方程，汇总对数关系、指数形式与
`p_r > p∞`。
[English] **Main theorem**: the Kelvin equation for a convex spherical droplet,
collecting the logarithmic relation, the exponential form, and `p_r > p∞`. -/
theorem kelvin_equation : KelvinEquationStatement := by
  intro M r p hr hp heq
  exact ⟨log_relation M hr hp heq, pressure_eq M hr hp heq,
    pressure_gt M hr hp heq⟩

/-! ### Planar limit / 平面极限 -/

/-- 【中文】把 `kelvinExponent` 写成常数除以 `r` 的形式。
[English] Rewrite `kelvinExponent` as a constant divided by `r`. -/
theorem kelvinExponent_eq_div (M : KelvinModel) {r : ℝ} (hr : r ≠ 0) :
    kelvinExponent M r =
      (2 * M.gamma * M.Vm / (M.constants.R * M.T)) / r := by
  unfold kelvinExponent
  field_simp

/-- 【中文】**平面极限**：若 `p(r)` 在每个 `r > 0` 处是正值的液滴平衡蒸气
压，则 `r → ∞` 时 `p(r) → p∞`。
[English] **Planar limit**: if `p(r)` is a positive droplet equilibrium vapor
pressure at every `r > 0`, then `p(r) → p∞` as `r → ∞`. -/
theorem kelvin_tendsto : KelvinTendstoStatement := by
  intro M p hp heq
  set c : ℝ := 2 * M.gamma * M.Vm / (M.constants.R * M.T) with hc
  have hpoint : ∀ r : ℝ, 0 < r → p r = M.pInf * Real.exp (c / r) := by
    intro r hr
    rw [pressure_eq M hr (hp r hr) (heq r hr)]
    unfold kelvinPressure
    rw [kelvinExponent_eq_div M (ne_of_gt hr), hc]
  have hlim :
      Tendsto (fun r : ℝ => M.pInf * Real.exp (c / r)) atTop (nhds M.pInf) := by
    have h1 : Tendsto (fun r : ℝ => c / r) atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds (x := c) (f := atTop)).div_atTop tendsto_id
    have h2 : Tendsto (fun r : ℝ => Real.exp (c / r)) atTop (nhds (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp h1
    have h3 := h2.const_mul M.pInf
    simpa using h3
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (hpoint r hr).symm

/-! ### Signed curvature / 有符号曲率 -/

/-- 【中文】有符号曲率的对数关系：`log(p/p∞) = γVmκ/(RT)`。
[English] Logarithmic relation at signed curvature: `log(p/p∞) = γVmκ/(RT)`. -/
theorem kappa_log (M : KelvinModel) {kappa p : ℝ} (_hp : 0 < p)
    (heq : SignedCurvatureEquilibrium M kappa p) :
    Real.log (p / M.pInf) = kelvinExponentKappa M kappa := by
  have hRT : 0 < M.constants.R * M.T := M.RT_pos
  have hmain :
      M.constants.R * M.T * Real.log (p / M.pInf) = M.Vm * (M.gamma * kappa) := by
    have h := heq
    unfold SignedCurvatureEquilibrium chemicalPotentialVapor chemicalPotentialLiquid at h
    have hsub : M.pInf + M.gamma * kappa - M.pInf = M.gamma * kappa := by ring
    rw [hsub] at h
    linarith
  have hlog :
      Real.log (p / M.pInf) = M.Vm * (M.gamma * kappa) / (M.constants.R * M.T) := by
    rw [eq_div_iff (ne_of_gt hRT)]
    rw [mul_comm (Real.log (p / M.pInf)) (M.constants.R * M.T)]
    exact hmain
  rw [hlog]
  unfold kelvinExponentKappa
  field_simp [ne_of_gt hRT]

/-- 【中文】有符号曲率的对数关系命题。
[English] The signed-curvature logarithmic statement. -/
theorem kelvin_kappa_log : KelvinKappaLogStatement := by
  intro M kappa p hp heq
  exact kappa_log M hp heq

/-- 【中文】有符号曲率的指数形式：`p(κ) = p∞ exp(γVmκ/(RT))`。
[English] Exponential form at signed curvature: `p(κ) = p∞ exp(γVmκ/(RT))`. -/
theorem kappa_pressure (M : KelvinModel) {kappa p : ℝ} (hp : 0 < p)
    (heq : SignedCurvatureEquilibrium M kappa p) :
    p = kelvinPressureKappa M kappa := by
  have hlog := kappa_log M hp heq
  have hexp : Real.exp (kelvinExponentKappa M kappa) = p / M.pInf := by
    rw [← hlog]
    exact Real.exp_log (div_pos hp M.pInf_pos)
  unfold kelvinPressureKappa
  rw [hexp]
  field_simp [ne_of_gt M.pInf_pos]

/-- 【中文】有符号曲率的指数形式命题。
[English] The signed-curvature exponential-form statement. -/
theorem kelvin_kappa_pressure : KelvinKappaPressureStatement := by
  intro M kappa p hp heq
  exact kappa_pressure M hp heq

/-- 【中文】正曲率升压：`0 < κ → p∞ < p(κ)`。
[English] Positive curvature raises the pressure: `0 < κ → p∞ < p(κ)`. -/
theorem kappa_pos (M : KelvinModel) {kappa : ℝ} (hκ : 0 < kappa) :
    M.pInf < kelvinPressureKappa M kappa := by
  have hc : 0 < kelvinExponentKappa M kappa := kelvinExponentKappa_pos M hκ
  have hexp : 1 < Real.exp (kelvinExponentKappa M kappa) :=
    Real.one_lt_exp_iff.mpr hc
  unfold kelvinPressureKappa
  calc M.pInf = M.pInf * 1 := (mul_one M.pInf).symm
    _ < M.pInf * Real.exp (kelvinExponentKappa M kappa) :=
        mul_lt_mul_of_pos_left hexp M.pInf_pos

/-- 【中文】正曲率命题。
[English] The positive-curvature statement. -/
theorem kelvin_kappa_pos : KelvinKappaPosStatement := by
  intro M kappa hκ
  exact kappa_pos M hκ

/-- 【中文】负曲率降压：`κ < 0 → p(κ) < p∞`。
[English] Negative curvature lowers the pressure: `κ < 0 → p(κ) < p∞`. -/
theorem kappa_neg (M : KelvinModel) {kappa : ℝ} (hκ : kappa < 0) :
    kelvinPressureKappa M kappa < M.pInf := by
  have hneg : kelvinExponentKappa M kappa < 0 := kelvinExponentKappa_neg M hκ
  have hexp : Real.exp (kelvinExponentKappa M kappa) < 1 :=
    Real.exp_lt_one_iff.mpr hneg
  unfold kelvinPressureKappa
  calc M.pInf * Real.exp (kelvinExponentKappa M kappa)
      < M.pInf * 1 := mul_lt_mul_of_pos_left hexp M.pInf_pos
    _ = M.pInf := mul_one M.pInf

/-- 【中文】负曲率命题。
[English] The negative-curvature statement. -/
theorem kelvin_kappa_neg : KelvinKappaNegStatement := by
  intro M kappa hκ
  exact kappa_neg M hκ

/-- 【中文】零曲率退化为平面值：`p(0) = p∞`。
[English] Zero curvature reduces to the planar value: `p(0) = p∞`. -/
theorem kappa_zero (M : KelvinModel) : kelvinPressureKappa M 0 = M.pInf := by
  unfold kelvinPressureKappa kelvinExponentKappa
  simp

/-- 【中文】零曲率命题。
[English] The zero-curvature statement. -/
theorem kelvin_kappa_zero : KelvinKappaZeroStatement := by
  intro M
  exact kappa_zero M

/-- 【中文】曲率趋于零的连续性：`κ → 0` 时 `p(κ) → p∞`。
[English] Continuity as the curvature vanishes: `p(κ) → p∞` as `κ → 0`. -/
theorem kappa_tendsto (M : KelvinModel) :
    Tendsto (kelvinPressureKappa M) (nhds 0) (nhds M.pInf) := by
  have harg : Tendsto (fun k : ℝ => kelvinExponentKappa M k) (nhds 0) (nhds 0) := by
    have hg : Tendsto
        (fun k : ℝ => (M.gamma * M.Vm / (M.constants.R * M.T)) * k)
        (nhds 0) (nhds 0) := by
      simpa using
        (tendsto_const_nhds (x := M.gamma * M.Vm / (M.constants.R * M.T))
          (f := nhds (0 : ℝ))).mul tendsto_id
    refine hg.congr' ?_
    filter_upwards with k
    unfold kelvinExponentKappa
    field_simp
  have hexp : Tendsto (fun k : ℝ => Real.exp (kelvinExponentKappa M k))
      (nhds 0) (nhds (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp harg
  have h3 := hexp.const_mul M.pInf
  unfold kelvinPressureKappa
  simpa using h3

/-- 【中文】曲率趋于零的连续性命题。
[English] The curvature-continuity statement. -/
theorem kelvin_kappa_tendsto : KelvinKappaTendstoStatement := by
  intro M
  exact kappa_tendsto M

/-! ### Droplet consistency and strict deviation / 球滴一致性与严格偏离 -/

/-- 【中文】球滴一致性：`κ = 2/r` 时有符号曲率公式与球滴公式一致。
[English] Droplet consistency: at `κ = 2/r` the signed-curvature formula and
the droplet formula agree. -/
theorem droplet_eq_kappa (M : KelvinModel) {r : ℝ} (hr : r ≠ 0) :
    kelvinPressure M r = kelvinPressureKappa M (2 / r) := by
  unfold kelvinPressure kelvinPressureKappa kelvinExponent kelvinExponentKappa
  have harg : 2 * M.gamma * M.Vm / (r * M.constants.R * M.T) =
      M.gamma * M.Vm * (2 / r) / (M.constants.R * M.T) := by
    field_simp
  rw [harg]

/-- 【中文】球滴一致性命题。
[English] The droplet-consistency statement. -/
theorem kelvin_droplet_kappa : KelvinDropletKappaStatement := by
  intro M r hr
  exact droplet_eq_kappa M hr

/-- 【中文】有限半径下蒸气压严格偏离平面值。
[English] At finite radius the vapor pressure deviates strictly from the planar
value. -/
theorem pressure_ne (M : KelvinModel) {r : ℝ} (hr : 0 < r) :
    kelvinPressure M r ≠ M.pInf := by
  have hlt : M.pInf < kelvinPressure M r := by
    have h := kappa_pos M (kappa := 2 / r) (by positivity)
    rwa [← droplet_eq_kappa M (ne_of_gt hr)] at h
  exact ne_of_gt hlt

/-- 【中文】严格偏离命题。
[English] The strict-deviation statement. -/
theorem kelvin_pressure_ne : KelvinPressureNeStatement := by
  intro M r hr
  exact pressure_ne M hr

/-- 【中文】Kelvin 蒸气压恒为正。
[English] The Kelvin vapor pressure is always positive. -/
theorem pressure_pos (M : KelvinModel) (r : ℝ) : 0 < kelvinPressure M r := by
  unfold kelvinPressure
  exact mul_pos M.pInf_pos (Real.exp_pos _)

/-- 【中文】正性命题。
[English] The positivity statement. -/
theorem kelvin_pressure_pos : KelvinPressurePosStatement := by
  intro M r
  exact pressure_pos M r

/-! ### Concrete witnesses / 具体见证 -/

/-- 【中文】见证用的无量纲常量包：`R = 1`（其余常量同样取 1，仅用于见证）。
[English] Dimensionless constants package for the witness: `R = 1` (the other
constants are also set to 1; used only as a witness). -/
def witnessConstants : PhysicalConstants where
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

/-- 【中文】见证用的无量纲模型：`T = γ = Vm = p∞ = 1`、`μ0 = 0`。
[English] Dimensionless model for the witness: `T = γ = Vm = p∞ = 1`,
`μ0 = 0`. -/
def witnessModel : KelvinModel where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  gamma := 1
  gamma_pos := by norm_num
  Vm := 1
  Vm_pos := by norm_num
  pInf := 1
  pInf_pos := by norm_num
  mu0 := 0

/-- 【中文】见证模型在 `r = 1`、`p = e²` 处满足液滴平衡条件。
[English] The witness model satisfies the droplet equilibrium condition at
`r = 1` and `p = e²`. -/
theorem witness_equilibrium : DropletEquilibrium witnessModel 1 (Real.exp 2) := by
  unfold DropletEquilibrium chemicalPotentialVapor chemicalPotentialLiquid
    dropletLiquidPressure laplacePressure witnessModel witnessConstants
  norm_num

/-- 【中文】非空性见证：在见证模型上取 `r = 1`、`p = e²`，平衡条件成立，
`p > p∞` 且 `log(p/p∞) = 2`。
[English] Non-emptiness witness: on the witness model with `r = 1` and
`p = e²`, the equilibrium condition holds, `p > p∞`, and `log(p/p∞) = 2`. -/
theorem kelvin_witness : KelvinWitnessStatement := by
  refine ⟨witnessModel, 1, Real.exp 2, by norm_num, Real.exp_pos 2,
    witness_equilibrium, ?_, ?_⟩
  · simp [witnessModel, Real.one_lt_exp_iff]
  · simp [witnessModel, Real.log_exp]

/-- 【中文】把主定理 `Kelvin.kelvin_equation` 应用到见证实例：得到
`log(e²/p∞) = kelvinExponent witnessModel 1` 与 `p∞ < e²`，后者即
`1 < e²`，故结论非空且指数严格为正（`log` 值为 `2 ≠ 0`）。
[English] Applies the main theorem `Kelvin.kelvin_equation` to the witness
instance: it yields `log(e²/p∞) = kelvinExponent witnessModel 1` and
`p∞ < e²`, i.e. `1 < e²`, so the conclusion is non-vacuous and the exponent is
strictly positive (the `log` value is `2 ≠ 0`). -/
theorem kelvin_witness_instance :
    Real.log (Real.exp 2 / witnessModel.pInf) = kelvinExponent witnessModel 1 ∧
      witnessModel.pInf < Real.exp 2 := by
  have h := kelvin_equation witnessModel (r := 1) (p := Real.exp 2)
    (by norm_num) (Real.exp_pos 2) witness_equilibrium
  exact ⟨h.1, h.2.2⟩

/-- 【中文】凹液面见证：在见证模型上取 `κ = -2`，则 `p(κ) < p∞`。
[English] Concave-surface witness: on the witness model with `κ = -2`, one has
`p(κ) < p∞`. -/
theorem kelvin_concave_witness : KelvinConcaveWitnessStatement := by
  refine ⟨witnessModel, -2, by norm_num, ?_⟩
  simpa [witnessModel] using kappa_neg witnessModel (kappa := -2) (by norm_num)

end

end Kelvin
