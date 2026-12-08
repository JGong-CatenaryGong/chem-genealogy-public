/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Proofs/Limits.lean — 适用范围：吸光系数随浓度变化 / range of validity: concentration-dependent
  absorptivity

  【中文】卡片最后一句说这些关系“属于极限定律，高浓度或吸光系数随浓度变化时不保证线性”。
  本模块给出一个严格的见证：取摩尔吸光系数 $\varepsilon(C)=1/(1+C)$（随浓度下降），对每个固定的
  浓度 $C$，光束 `decliningBeam C` 仍满足微分衰减定律，其吸光度也仍是 $A=\varepsilon(C)\,b\,C$
  的形式；但把 $A$ 看成浓度 $C$ 的函数时
  $$A(2)=\tfrac23\ne 2\,A(1)=1 .$$
  也就是说线性 $A(C)\propto C$ 不是微分定律本身的推论，它依赖 $\alpha$（即 $\varepsilon$）与
  浓度无关。工件不形式化饱和、散射、杂散光、多色性、化学转化本身（卡片没有给出它们的模型），
  只把它们理解为“定律的前提条件”。

  [English] The last sentence of the card says that these relations "are limiting laws and need not
  remain linear at high concentration or when absorptivity depends on concentration". This module
  gives a rigorous witness: with the molar absorptivity $\varepsilon(C)=1/(1+C)$ (decreasing with
  concentration), the beam `decliningBeam C` still satisfies the differential attenuation law for
  every fixed concentration $C$, and its absorbance still has the form $A=\varepsilon(C)\,b\,C$; but
  as a function of the concentration,
  $$A(2)=\tfrac23\ne 2\,A(1)=1 .$$
  Hence the linearity $A(C)\propto C$ is not a consequence of the differential law alone; it relies
  on $\alpha$ (i.e. $\varepsilon$) being independent of the concentration. The artifact does not
  formalize saturation, scattering, stray light, polychromaticity or chemical transformation
  themselves (the card gives no model for them); they are understood only as premises of the law.
-/
import Proofs.Absorbance

open Set

namespace Beer

section Limits

/-- 【中文】示例中每个浓度 $C$ 的光束都满足微分衰减定律（系数 $\varepsilon(C)\ln 10\,C$）。

[English] In the example, the beam of every concentration $C$ satisfies the differential attenuation
law (with coefficient $\varepsilon(C)\ln 10\,C$). -/
theorem declining_holds_law (C : ℝ) :
    attenuationLaw (decliningBeam C) (decliningAbsorptivity C * Real.log 10 * C) 1 :=
  expBeam_satisfies_law 1 _ 1

/-- 【中文】参考光束在单位光程上的吸光度：$A=k/\ln 10$（供具体计算使用）。

[English] Absorbance of the reference beam over a unit path: $A=k/\ln 10$ (used for concrete
computations). -/
theorem decadicAbsorbance_expBeam (k : ℝ) : decadicAbsorbance 1 (expBeam 1 k 1) = k / Real.log 10 := by
  have h := decadicAbsorbance_of_law (P := expBeam 1 k) (k := k) (b := 1)
    (by rw [expBeam_zero]; norm_num) (expBeam_satisfies_law 1 k 1)
    (Set.right_mem_Icc.mpr (by norm_num))
  rw [expBeam_zero] at h
  rw [h, mul_one]

/-- 【中文】示例中浓度为 $C$ 的样品的吸光度：$A(C)=\varepsilon(C)\,C$（$b=1$）。Beer–Lambert 的
形式 $A=\varepsilon bC$ 对每个固定的 $C$ 都成立，只是 $\varepsilon$ 本身随 $C$ 变化。

[English] Absorbance of the sample of concentration $C$ in the example: $A(C)=\varepsilon(C)\,C$
(with $b=1$). The Beer–Lambert form $A=\varepsilon bC$ still holds for every fixed $C$; only
$\varepsilon$ itself varies with $C$. -/
theorem declining_absorbance_eq (C : ℝ) : decliningAbsorbance C = decliningAbsorptivity C * C := by
  rw [decliningAbsorbance, decliningBeam, decadicAbsorbance_expBeam]
  have h : decliningAbsorptivity C * Real.log 10 * C = decliningAbsorptivity C * C * Real.log 10 := by
    ring
  rw [h, mul_div_cancel_right₀ _ log_ten_ne_zero]

/-- 【中文】示例的摩尔吸光系数确实随浓度变化：$\varepsilon(2)<\varepsilon(1)$，且在 $C\ge0$ 上
非负（因此可以放进 kernel 接口）。

[English] The absorptivity of the example really varies with the concentration:
$\varepsilon(2)<\varepsilon(1)$, and it is nonnegative for $C\ge0$ (so it fits the kernel
interface). -/
theorem decliningAbsorptivity_decreases :
    decliningAbsorptivity 2 < decliningAbsorptivity 1 := by
  norm_num [decliningAbsorptivity]

theorem decliningAbsorptivity_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ decliningAbsorptivity C := by
  unfold decliningAbsorptivity
  positivity

/-- 【中文】**见证**：吸光系数随浓度变化时线性失效。$A(2)\ne 2\,A(1)$，即浓度加倍时吸光度不
加倍（实际为 $2/3$ 对 $1$）。

[English] **Witness**: linearity fails when the absorptivity depends on the concentration.
$A(2)\ne2\,A(1)$: doubling the concentration does not double the absorbance (the values are $2/3$
and $1$). -/
theorem declining_not_linear : decliningAbsorbance 2 ≠ 2 * decliningAbsorbance 1 := by
  rw [declining_absorbance_eq, declining_absorbance_eq]
  norm_num [decliningAbsorptivity]

end Limits

end Beer
