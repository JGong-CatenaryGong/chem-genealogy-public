/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Proofs/Mixtures.lean — 多组分的吸光度加和性 / absorbance additivity for mixtures

  【中文】卡片的加和性 $A_{\text{mix}}=\sum_i\varepsilon_ibC_i$ 有两种等价的来源，本模块把两者都
  做成定理：
  * 公理式：混合光束 $P$ 满足总衰减系数为各组分之和的微分定律 $P'=-\big(\sum_i\alpha_iC_i\big)P$
    （`absorbance_additive_fintype`）；
  * 构造式：“非相互作用”取数学形式“各组分透射比相乘”，即
    $P_{\text{mix}}(x)=P_0\prod_iP_i(x)/P_i(0)$。先证有限乘积的求导法则 `hasDerivAt_prod`，
    再证这样构造的光束确实满足总系数为 $\sum_i\alpha_iC_i$ 的微分定律
    （`productBeam_satisfies_law`），于是它的吸光度等于各组分的 $\varepsilon_ibC_i$ 之和
    （`absorbance_additive_of_independent`）。
  沿光程的“可加性”（相邻两层介质的吸光度相加、透射比相乘）也放在这里。

  [English] The card's additivity $A_{\text{mix}}=\sum_i\varepsilon_ibC_i$ has two equivalent
  origins, both made into theorems here:
  * axiomatic: the mixture beam $P$ satisfies the differential law whose total attenuation
    coefficient is the sum of the components', $P'=-\big(\sum_i\alpha_iC_i\big)P$
    (`absorbance_additive_fintype`);
  * constructive: "noninteracting" is taken in the mathematical form "the component
    transmittances multiply", i.e. $P_{\text{mix}}(x)=P_0\prod_iP_i(x)/P_i(0)$. One first proves
    the product rule for finite products `hasDerivAt_prod`, then that the beam constructed this way
    does satisfy the differential law with total coefficient $\sum_i\alpha_iC_i$
    (`productBeam_satisfies_law`), so its absorbance is the sum of the components'
    $\varepsilon_ibC_i$ (`absorbance_additive_of_independent`).
  The "additivity along the path" (absorbances of consecutive layers add, transmittances multiply)
  is also placed here.
-/
import Proofs.Absorbance

open Set

namespace Beer

section Mixtures

open Classical in
/-- 【中文】有限乘积的求导法则（本工件自证，Mathlib 没有现成的 `HasDerivAt` 版本）：若每个因子
$g_i$ 在 $x$ 处满足 $g_i'=-k_i\,g_i$，则乘积满足
$(\prod_i g_i)'=-\big(\sum_ik_i\big)\prod_ig_i$。这是“衰减系数相加”的来源。

[English] Product rule for finite products (proved here; Mathlib has no ready-made `HasDerivAt`
version): if every factor $g_i$ satisfies $g_i'=-k_i\,g_i$ at $x$, then the product satisfies
$(\prod_i g_i)'=-\big(\sum_ik_i\big)\prod_ig_i$. This is where "attenuation coefficients add"
comes from. -/
theorem hasDerivAt_prod {ι : Type*} {k : ι → ℝ} {g : ι → ℝ → ℝ} {x : ℝ} :
    ∀ s : Finset ι, (∀ i ∈ s, HasDerivAt (g i) (-(k i) * g i x) x) →
      HasDerivAt (fun y => ∏ i ∈ s, g i y) (-(∑ i ∈ s, k i) * ∏ i ∈ s, g i x) x := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    simpa using hasDerivAt_const x (1 : ℝ)
  | insert i s hi ih =>
    intro h
    have hi' := h i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hi'.mul hs).congr_deriv (by ring)

/-- 【中文】各组分分别满足微分定律时，透射比相乘得到的混合光束满足总衰减系数为
$\sum_i\alpha_iC_i$ 的微分定律。不需要任何正性。

[English] When each component satisfies the differential law on its own, the mixture beam obtained
by multiplying the transmittances satisfies the differential law with total attenuation coefficient
$\sum_i\alpha_iC_i$. No positivity is needed. -/
theorem productBeam_satisfies_law {ι : Type*} [Fintype ι] (P₀ : ℝ) (P : ι → ℝ → ℝ)
    (α c : ι → ℝ) (b : ℝ) (hlaw : ∀ i, attenuationLaw (P i) (α i * c i) b) :
    attenuationLaw (productBeam P₀ P) (∑ i, α i * c i) b := by
  classical
  intro x hx
  have hf : ∀ i, HasDerivAt (fun y => P i y / P i 0) (-(α i * c i) * (P i x / P i 0)) x :=
    fun i => ((hlaw i x hx).div_const (P i 0)).congr_deriv (by ring)
  have hp : HasDerivAt (fun y => ∏ i ∈ Finset.univ, (fun i y => P i y / P i 0) i y)
      (-(∑ i ∈ Finset.univ, α i * c i) *
        ∏ i ∈ Finset.univ, (fun i y => P i y / P i 0) i x) x :=
    hasDerivAt_prod (Finset.univ) (fun i _ => hf i)
  exact (hp.const_mul P₀).congr_deriv (by simp only [productBeam]; ring)

/-- 【中文】加和性（一般有限组分类型）：若混合光束 $P$ 满足总衰减系数为
$\sum_i\alpha_iC_i$ 的微分定律，则它的十进制吸光度等于各组分用 kernel 接口
`interface (α i) b` 算出的吸光度之和。

[English] Additivity (general finite component type): if the mixture beam $P$ satisfies the
differential law with total attenuation coefficient $\sum_i\alpha_iC_i$, then its decadic
absorbance equals the sum of the absorbances the components get from the kernel interfaces
`interface (α i) b`. -/
theorem absorbance_additive_fintype {ι : Type*} [Fintype ι] {P : ℝ → ℝ} {α c : ι → ℝ} {b : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hb : 0 < b) (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P (∑ i, α i * c i) b) :
    decadicAbsorbance (P 0) (P b) = ∑ i, (interface (α i) b (hα i) hb).absorbance (c i) := by
  have hsum : (∑ i, α i * c i) * b / Real.log 10
      = ∑ i, (interface (α i) b (hα i) hb).absorbance (c i) := by
    rw [Finset.sum_congr rfl (fun i _ => interface_absorbance (α i) b (hα i) hb (c i)),
      ← Finset.sum_div, Finset.sum_mul]
  rw [decadicAbsorbance_of_law hP0 hlaw (Set.right_mem_Icc.mpr hb.le), hsum]

/-- 【中文】混合光束的入射功率：各组分入射功率非零时 $P_{\text{mix}}(0)=P_0$。

[English] Incident power of the mixture beam: $P_{\text{mix}}(0)=P_0$ when the incident powers of
the components are nonzero. -/
theorem productBeam_zero {ι : Type*} [Fintype ι] {P₀ : ℝ} (P : ι → ℝ → ℝ)
    (hpos : ∀ i, P i 0 ≠ 0) : productBeam P₀ P 0 = P₀ := by
  have hone : ∏ i, (P i 0 / P i 0) = 1 := Finset.prod_eq_one (fun i _ => div_self (hpos i))
  simp only [productBeam, hone, mul_one]

/-- 【中文】加和性（构造式）：各组分光束 $P_i$ 分别满足微分定律且入射功率为正时，透射比相乘
得到的混合光束的吸光度等于 $\sum_i\varepsilon_ibC_i$。

[English] Additivity (constructive form): when the component beams $P_i$ each satisfy the
differential law with positive incident power, the mixture beam obtained by multiplying the
transmittances has absorbance $\sum_i\varepsilon_ibC_i$. -/
theorem absorbance_additive_of_independent {ι : Type*} [Fintype ι] {P₀ b : ℝ}
    (P : ι → ℝ → ℝ) (α c : ι → ℝ) (hP0 : 0 < P₀) (hpos : ∀ i, 0 < P i 0) (hα : ∀ i, 0 ≤ α i)
    (hb : 0 < b) (hlaw : ∀ i, attenuationLaw (P i) (α i * c i) b) :
    decadicAbsorbance (productBeam P₀ P 0) (productBeam P₀ P b)
      = ∑ i, (interface (α i) b (hα i) hb).absorbance (c i) := by
  have hzero : productBeam P₀ P 0 = P₀ := productBeam_zero P (fun i => ne_of_gt (hpos i))
  have hpos0 : 0 < productBeam P₀ P 0 := by
    rw [hzero]
    exact hP0
  have h := absorbance_additive_fintype (P := productBeam P₀ P) hα hb hpos0
    (productBeam_satisfies_law P₀ P α c b hlaw)
  rw [hzero] at h ⊢
  exact h

/-- 【中文】加和性的两组分形式：$A_{\text{mix}}=\varepsilon_1bC_1+\varepsilon_2bC_2$。

[English] Two-component form of additivity: $A_{\text{mix}}=\varepsilon_1bC_1+\varepsilon_2bC_2$. -/
theorem absorbance_additive_two {P : ℝ → ℝ} {α₁ α₂ C₁ C₂ b : ℝ}
    (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hb : 0 < b) (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P (α₁ * C₁ + α₂ * C₂) b) :
    decadicAbsorbance (P 0) (P b)
      = (interface α₁ b h₁ hb).absorbance C₁ + (interface α₂ b h₂ hb).absorbance C₂ := by
  have hs : (∑ i : Fin 2, (![α₁, α₂] i) * (![C₁, C₂] i)) = α₁ * C₁ + α₂ * C₂ := by
    simp [Fin.sum_univ_two]
  have h := absorbance_additive_fintype (ι := Fin 2) (P := P) (α := ![α₁, α₂]) (c := ![C₁, C₂])
    (by rw [Fin.forall_fin_two]; exact ⟨h₁, h₂⟩) hb hP0 (by rw [hs]; exact hlaw)
  simpa using h

/-- 【中文】混合物的透射比是各组分透射比之积：$P(b)/P(0)=\prod_i10^{-A_i}$（由加和性与
`Real.rpow_sum_of_pos` 得到）。

[English] The transmittance of the mixture is the product of the component transmittances:
$P(b)/P(0)=\prod_i10^{-A_i}$ (from additivity and `Real.rpow_sum_of_pos`). -/
theorem transmittance_prod {ι : Type*} [Fintype ι] {P : ℝ → ℝ} {α c : ι → ℝ} {b : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hb : 0 < b) (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P (∑ i, α i * c i) b) :
    P b / P 0 = ∏ i, (10 : ℝ) ^ (-(interface (α i) b (hα i) hb).absorbance (c i)) := by
  have h1 : P b / P 0 = (10 : ℝ) ^ (-(decadicAbsorbance (P 0) (P b))) :=
    (transmittance_of_decadicAbsorbance hP0
      (pos_of_law hP0 hlaw _ (Set.right_mem_Icc.mpr hb.le))).symm
  rw [h1, absorbance_additive_fintype hα hb hP0 hlaw, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num)]

/-- 【中文】沿光程的可加性：相邻两层 $[0,x]$ 与 $[x,x+y]$ 的吸光度相加。

[English] Additivity along the path: the absorbances of the consecutive layers $[0,x]$ and
$[x,x+y]$ add up. -/
theorem path_additivity {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : x + y ∈ Set.Icc 0 b) :
    decadicAbsorbance (P 0) (P (x + y))
      = decadicAbsorbance (P 0) (P x) + decadicAbsorbance (P x) (P (x + y)) := by
  rw [decadicAbsorbance_of_law hP0 hlaw hy, decadicAbsorbance_of_law hP0 hlaw hx,
    decadicAbsorbance_two_points hP0 hlaw hx hy]
  ring

/-- 【中文】沿光程的透射比相乘：$[0,x+y]$ 的透射比等于 $[0,x]$ 与 $[x,x+y]$ 的透射比之积。

[English] Transmittances multiply along the path: the transmittance of $[0,x+y]$ is the product of
the transmittances of $[0,x]$ and $[x,x+y]$. -/
theorem transmittance_mul {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : x + y ∈ Set.Icc 0 b) :
    P (x + y) / P 0 = (P x / P 0) * (P (x + y) / P x) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := Set.left_mem_Icc.mpr (le_trans hx.1 hx.2)
  have h : k * (0 - x) + k * (x - (x + y)) = k * (0 - (x + y)) := by ring
  rw [exp_ratio_two_points hP0 hlaw hy h0, exp_ratio_two_points hP0 hlaw hx h0,
    exp_ratio_two_points hP0 hlaw hy hx, ← Real.exp_add, h]

end Mixtures

end Beer
