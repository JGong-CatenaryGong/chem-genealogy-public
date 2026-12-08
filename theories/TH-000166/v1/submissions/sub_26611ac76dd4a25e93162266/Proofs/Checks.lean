/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Proofs/Checks.lean — 非空性与非平凡性检查 / non-emptiness and non-triviality checks

  【中文】本模块用具体计算说明各主定理不是定义展开，而且假设不是空洞的、也不是多余的：
  * `exists_law_beam`、`exists_mixture_beam`、`independent_components_exist`：模型非空——主定理
    的假设可以被具体的指数光束满足；
  * `check_absorbance_one`、`check_transmittance_tenth`：$A=1$ 当且仅当 $T=1/10$（以 10 为底的
    约定的自洽性）；
  * `log_ten_ne_one`、`check_decadic_not_natural`：$\ln 10\ne1$，十进制吸光度不等于负自然对数，
    所以 $\varepsilon=\alpha/\ln 10$ 与 $\alpha$ 的区别是实质性的；
  * `check_unit_cell`、`check_main_concrete`、`check_blank`：主定理在具体光束上的取值
    $A=1$、$A=2$、$A=0$；
  * `check_linear_ideal`：$\alpha$ 为常数时 $A(2C)=2A(C)$，与 `declining_not_linear` 形成对照；
  * `check_law_needed`：不满足微分定律的光束（恒为 1）使主定理的结论不成立——结论不是同义反复；
  * `check_positivity_needed`：零光束满足定律但对数关系失效——正性假设不可去掉；
  * `check_mixture_concrete`：两组分 $1+2=3$；`check_path_additivity`：相邻两层的可加性。

  [English] This module gives concrete computations showing that the main theorems are not
  definitional unfoldings and that their hypotheses are neither vacuous nor redundant:
  * `exists_law_beam`, `exists_mixture_beam`, `independent_components_exist`: the model is
    nonempty, the hypotheses of the main theorems are satisfied by concrete exponential beams;
  * `check_absorbance_one`, `check_transmittance_tenth`: $A=1$ iff $T=1/10$ (consistency of the
    base-10 convention);
  * `log_ten_ne_one`, `check_decadic_not_natural`: $\ln 10\ne1$, the decadic absorbance differs
    from the negative natural logarithm, so the distinction between $\varepsilon=\alpha/\ln 10$
    and $\alpha$ is substantive;
  * `check_unit_cell`, `check_main_concrete`, `check_blank`: the main theorem evaluated on
    concrete beams gives $A=1$, $A=2$, $A=0$;
  * `check_linear_ideal`: with constant $\alpha$, $A(2C)=2A(C)$, in contrast with
    `declining_not_linear`;
  * `check_law_needed`: a beam that does not satisfy the law (identically $1$) makes the
    conclusion of the main theorem fail, so it is not a tautology;
  * `check_positivity_needed`: the zero beam satisfies the law but the logarithmic relation
    fails, so the positivity hypothesis cannot be dropped;
  * `check_mixture_concrete`: two components, $1+2=3$; `check_path_additivity`: additivity of
    consecutive layers.
-/
import Proofs.Mixtures
import Proofs.Limits

open Set

namespace Beer

section Checks

/-! ### 非空性 / Non-emptiness -/

/-- 【中文】对任意衰减系数 $k$ 与光程 $b$，存在入射功率为正且满足微分衰减定律的光束
（取参考光束）。因此主定理的假设是可满足的。

[English] For every attenuation coefficient $k$ and path length $b$ there is a beam with positive
incident power satisfying the differential attenuation law (take the reference beam). Hence the
hypotheses of the main theorems are satisfiable. -/
theorem exists_law_beam (k b : ℝ) : ∃ P : ℝ → ℝ, 0 < P 0 ∧ attenuationLaw P k b :=
  ⟨expBeam 1 k, by rw [expBeam_zero]; norm_num, expBeam_satisfies_law 1 k b⟩

/-- 【中文】对任意组分参数，存在满足混合物微分定律的光束（加和性定理的假设非空）。

[English] For arbitrary component parameters there is a beam satisfying the mixture differential law
(the hypotheses of the additivity theorem are nonempty). -/
theorem exists_mixture_beam {ι : Type*} [Fintype ι] (α c : ι → ℝ) (b : ℝ) :
    ∃ P : ℝ → ℝ, 0 < P 0 ∧ attenuationLaw P (∑ i, α i * c i) b :=
  exists_law_beam _ _

/-- 【中文】对任意组分参数，存在分别满足各自微分定律且入射功率为正的组分光束族
（构造式加和性定理的假设非空）。

[English] For arbitrary component parameters there is a family of component beams, each with
positive incident power and satisfying its own differential law (the hypotheses of the
constructive additivity theorem are nonempty). -/
theorem independent_components_exist {ι : Type*} [Fintype ι] (α c : ι → ℝ) (b : ℝ) :
    ∃ P : ι → ℝ → ℝ, (∀ i, 0 < P i 0) ∧ ∀ i, attenuationLaw (P i) (α i * c i) b :=
  ⟨fun i => expBeam 1 (α i * c i), fun i => expBeam_pos (P₀ := 1) (by norm_num) (α i * c i) 0,
    fun i => expBeam_satisfies_law _ _ _⟩

/-! ### 以 10 为底的约定 / The base-10 convention -/

/-- 【中文】$A(1/10)=1$：透射 $10\%$ 对应吸光度 1。

[English] $A(1/10)=1$: transmitting $10\%$ corresponds to absorbance $1$. -/
theorem check_absorbance_one : decadicAbsorbance 1 (1 / 10 : ℝ) = 1 := by
  rw [decadicAbsorbance_eq (by norm_num) (by norm_num),
    show (1 : ℝ) / (1 / 10) = 10 by norm_num, div_self log_ten_ne_zero]

/-- 【中文】$10^{-1}=1/10$：吸光度 1 对应透射比 $1/10$（由一般互逆关系 `Beer.transmittance_of_decadicAbsorbance`
在具体数值上得到）。

[English] $10^{-1}=1/10$: absorbance $1$ corresponds to transmittance $1/10$ (the general inverse
relation `Beer.transmittance_of_decadicAbsorbance` evaluated on concrete numbers). -/
theorem check_transmittance_tenth : (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 10 := by
  have h := transmittance_of_decadicAbsorbance (P₀ := 1) (P_T := 1 / 10) (by norm_num) (by norm_num)
  rw [check_absorbance_one] at h
  simpa using h

/-- 【中文】$\ln 10\ne1$：由 `Real.exp_bound'` 给出的 $e\le 11/4<10$。这保证
$\varepsilon=\alpha/\ln 10$ 与 $\alpha$ 不是同一个常数。

[English] $\ln 10\ne1$: from the bound $e\le 11/4<10$ provided by `Real.exp_bound'`. This ensures
that $\varepsilon=\alpha/\ln 10$ and $\alpha$ are not the same constant. -/
theorem log_ten_ne_one : Real.log 10 ≠ 1 := by
  intro h
  have h1 : Real.exp 1 = 10 := by rw [← h, Real.exp_log (by norm_num)]
  have h2 := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (le_refl (1 : ℝ)) (n := 3) (by norm_num)
  rw [h1] at h2
  norm_num at h2

/-- 【中文】十进制吸光度不是负自然对数：$A(1/10)=1\ne\ln 10$。说明“以 10 为底”是实质性约定，
而不是记号上的差别。

[English] The decadic absorbance is not the negative natural logarithm:
$A(1/10)=1\ne\ln 10$. Hence "base 10" is a substantive convention, not a notational difference. -/
theorem check_decadic_not_natural :
    decadicAbsorbance 1 (1 / 10 : ℝ) ≠ -(Real.log (1 / 10 : ℝ)) := by
  rw [check_absorbance_one,
    show Real.log (1 / 10 : ℝ) = -(Real.log 10) by
      rw [Real.log_div (by norm_num) (by norm_num)]; simp,
    neg_neg]
  exact Ne.symm log_ten_ne_one

/-- 【中文】衰减系数为 $\ln 10$ 的参考光束在单位光程末端透射 $10\%$。

[English] The reference beam with attenuation coefficient $\ln 10$ transmits $10\%$ at the end of a
unit path. -/
theorem expBeam_unit : expBeam 1 (Real.log 10) 1 = 1 / 10 := by
  rw [expBeam, show -(Real.log 10) * 1 = -(Real.log 10) by ring, one_mul,
    Real.exp_neg, Real.exp_log (by norm_num), ← one_div]

/-- 【中文】不衰减的参考光束就是常数 $P_0$。

[English] The non-attenuating reference beam is the constant $P_0$. -/
theorem expBeam_const (P₀ : ℝ) (x : ℝ) : expBeam P₀ 0 x = P₀ := by
  simp [expBeam]

/-! ### 主定理的具体取值 / Concrete evaluations of the main theorem -/

/-- 【中文】“单位池”：$\alpha=\ln 10$、$b=1$、$C=1$ 时主定理给出 $A=1$。

[English] "Unit cell": for $\alpha=\ln 10$, $b=1$, $C=1$ the main theorem gives $A=1$. -/
theorem check_unit_cell :
    decadicAbsorbance (expBeam 1 (Real.log 10) 0) (expBeam 1 (Real.log 10) 1) = 1 := by
  rw [expBeam_zero, decadicAbsorbance_expBeam, div_self log_ten_ne_zero]

/-- 【中文】$\alpha=2\ln 10$、$b=1$、$C=1$ 时主定理给出 $A=2$（透射 $1\%$）。

[English] For $\alpha=2\ln 10$, $b=1$, $C=1$ the main theorem gives $A=2$ (transmission $1\%$). -/
theorem check_main_concrete :
    decadicAbsorbance (expBeam 1 (2 * Real.log 10) 0) (expBeam 1 (2 * Real.log 10) 1) = 2 := by
  rw [expBeam_zero, decadicAbsorbance_expBeam, mul_div_cancel_right₀ _ log_ten_ne_zero]

/-- 【中文】空白（$\alpha=0$ 或 $C=0$）：不衰减，吸光度为零。

[English] Blank ($\alpha=0$ or $C=0$): no attenuation, zero absorbance. -/
theorem check_blank : decadicAbsorbance (expBeam 5 0 0) (expBeam 5 0 3) = 0 := by
  rw [expBeam_const, expBeam_const, decadicAbsorbance_eq (by norm_num) (by norm_num),
    div_self (by norm_num : (5 : ℝ) ≠ 0), Real.log_one, zero_div]

/-- 【中文】理想情形下吸光度对浓度是线性的：$\alpha$ 为常数时 $A(2C)=2A(C)$。这与
`declining_not_linear`（吸光系数随浓度变化时不线性）形成对照。

[English] In the ideal case the absorbance is linear in the concentration: for constant $\alpha$,
$A(2C)=2A(C)$. This contrasts with `declining_not_linear` (nonlinear when the absorptivity
depends on the concentration). -/
theorem check_linear_ideal :
    decadicAbsorbance 1 (expBeam 1 (Real.log 10 * 2) 1)
      = 2 * decadicAbsorbance 1 (expBeam 1 (Real.log 10 * 1) 1) := by
  rw [decadicAbsorbance_expBeam, decadicAbsorbance_expBeam]
  ring

/-! ### 假设的必要性 / The hypotheses are needed -/

/-- 【中文】微分定律假设不可去掉：恒为 1 的光束（功率为正但不满足定律）不衰减，吸光度为 0，
不等于 $\varepsilon\,b\,C=1/\ln 10$。这说明主定理的结论不是同义反复。

[English] The differential-law hypothesis cannot be dropped: the beam identically $1$ (positive
power, but it does not satisfy the law) does not attenuate, its absorbance is $0$, which differs
from $\varepsilon\,b\,C=1/\ln 10$. Hence the conclusion of the main theorem is not a tautology. -/
theorem check_law_needed :
    decadicAbsorbance ((fun _ => (1 : ℝ)) 0) ((fun _ => (1 : ℝ)) 1)
      ≠ (interface 1 1 (by norm_num) (by norm_num)).absorbance 1 := by
  rw [decadicAbsorbance_eq (by norm_num) (by norm_num), div_self (by simp : (fun _ => (1 : ℝ)) 0 ≠ 0),
    Real.log_one, zero_div, interface_absorbance]
  simpa using Ne.symm (one_div_ne_zero log_ten_ne_zero)

/-- 【中文】正性假设不可去掉：零光束满足微分定律，但
$\ln(P(0)/P(1))=\ln 0=0\ne 1\cdot 1$。$P(0)>0$ 不能从定律中省去。

[English] The positivity hypothesis cannot be dropped: the zero beam satisfies the differential law,
but $\ln(P(0)/P(1))=\ln 0=0\ne1\cdot 1$. Hence $P(0)>0$ cannot be omitted from the law. -/
theorem check_positivity_needed :
    attenuationLaw (fun _ => (0 : ℝ)) 1 1 ∧
      Real.log ((fun _ => (0 : ℝ)) 0 / (fun _ => (0 : ℝ)) 1) ≠ (1 : ℝ) * 1 := by
  constructor
  · intro x _
    simpa using hasDerivAt_const x (0 : ℝ)
  · simp

/-! ### 加和性的具体计算 / Concrete computations for additivity -/

/-- 【中文】两组分示例：总吸光度 $3=1+2$，等于两个组分单独的吸光度之和；三个光束分别是
$\alpha=3\ln 10$、$\ln 10$、$2\ln 10$ 的参考光束（$b=1$、$C=1$）。

[English] Two-component example: the total absorbance $3=1+2$ equals the sum of the absorbances of
the two components on their own; the three beams are the reference beams with $\alpha=3\ln 10$,
$\ln 10$ and $2\ln 10$ (with $b=1$, $C=1$). -/
theorem check_mixture_concrete :
    decadicAbsorbance (expBeam 1 (3 * Real.log 10) 0) (expBeam 1 (3 * Real.log 10) 1)
        = decadicAbsorbance 1 (expBeam 1 (Real.log 10) 1)
            + decadicAbsorbance 1 (expBeam 1 (2 * Real.log 10) 1)
      ∧ decadicAbsorbance (expBeam 1 (3 * Real.log 10) 0) (expBeam 1 (3 * Real.log 10) 1) = 3 := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h₁ : 0 ≤ Real.log 10 := le_of_lt hlog
  have h₂ : 0 ≤ 2 * Real.log 10 := mul_nonneg (by norm_num) (le_of_lt hlog)
  have hP0 : 0 < expBeam 1 (3 * Real.log 10) 0 := by
    rw [expBeam_zero]
    norm_num
  have hk : Real.log 10 * 1 + 2 * Real.log 10 * 1 = 3 * Real.log 10 := by ring
  have h := absorbance_additive_two (P := expBeam 1 (3 * Real.log 10)) (α₁ := Real.log 10)
    (C₁ := 1) (α₂ := 2 * Real.log 10) (C₂ := 1) (b := 1) h₁ h₂ (by norm_num) hP0
    (by rw [hk]; exact expBeam_satisfies_law _ _ _)
  constructor
  · rw [h, interface_absorbance, interface_absorbance, decadicAbsorbance_expBeam,
      decadicAbsorbance_expBeam]
    simp only [mul_one]
  · rw [expBeam_zero, decadicAbsorbance_expBeam, mul_div_cancel_right₀ _ log_ten_ne_zero]

/-- 【中文】相邻两层的可加性：$[0,1]$ 的吸光度等于 $[0,1/2]$ 与 $[1/2,1]$ 的吸光度之和
（参考光束，$k=b=1$）。

[English] Additivity of consecutive layers: the absorbance of $[0,1]$ equals the sum of the
absorbances of $[0,1/2]$ and $[1/2,1]$ (reference beam with $k=b=1$). -/
theorem check_path_additivity :
    decadicAbsorbance (expBeam 1 1 0) (expBeam 1 1 (1 / 2 + 1 / 2))
      = decadicAbsorbance (expBeam 1 1 0) (expBeam 1 1 (1 / 2))
        + decadicAbsorbance (expBeam 1 1 (1 / 2)) (expBeam 1 1 (1 / 2 + 1 / 2)) := by
  have hP0 : 0 < expBeam 1 1 0 := by
    rw [expBeam_zero]
    norm_num
  have h := path_additivity (P := expBeam 1 1) (k := 1) (b := 1) hP0
    (expBeam_satisfies_law 1 1 1) (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 / 2 + 1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  rw [expBeam_zero] at h ⊢
  exact h

/-- 【中文】适用范围见证的具体数值：$A(1)=1/2$，$A(2)=2/3\ne1=2A(1)$。

[English] Concrete values of the range-of-validity witness: $A(1)=1/2$ and
$A(2)=2/3\ne1=2A(1)$. -/
theorem check_declining : decliningAbsorbance 1 = 1 / 2 ∧ decliningAbsorbance 2 = 2 / 3 := by
  constructor <;> rw [declining_absorbance_eq] <;> norm_num [decliningAbsorptivity]

end Checks

end Beer
