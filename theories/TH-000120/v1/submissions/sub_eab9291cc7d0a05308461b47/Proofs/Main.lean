/-
理想溶液、Raoult 定律与混合热力学（TH-000120）的主证明层。

内容分三组。

**第一组：核心数学引理（摩尔分数形式）。**
每个加项 $x_i\ln x_i$ 在 $x_i\in[0,1]$ 时非正（$x_i=0$ 项按约定为 $0$），故
$\sum_i x_i\ln x_i\le0$；若有两个不同组元的摩尔分数严格为正，则它们都严格
小于 $1$（因 $\sum_i x_i=1$），对应加项严格为负，故和严格小于 $0$。

**第二组：物质量形式与三个混合量。**
把 $x_i=n_i/N$ 代入并提取因子 $N$：$\sum_i n_i\ln(n_i/N)=N\sum_i x_i\ln x_i$。
结合第一组即得 $\Delta_{mix}S\ge0$、$\Delta_{mix}G\le0$ 及其严格版本；
$\Delta_{mix}H=\Delta_{mix}G+T\Delta_{mix}S=RT\,S-T\,R\,S=0$ 是恒等式。

**第三组：Raoult 定律。**
在「化学平衡 $\mu_i^{\mathrm{solution}}=\mu_i^{\mathrm{vap}}$」与「纯组元参考态
$\mu_i^*=\mu_i^{\circ}+RT\ln p_i^*$」两个显式假设下，两式相减给出
$RT\ln x_i=RT\ln(p_i/p_i^*)$；由 $RT>0$ 与 $\ln$ 在正数上的单射即得
$p_i=x_i p_i^*$。这两个假设是 Card 中「化学平衡」与「与理想蒸气平衡」的
字面形式化，不是新增的物理桥前提。
-/
import Statements

namespace Raoult

noncomputable section

/-! ## 核心数学引理（摩尔分数形式） -/

/-- 单个加项 $x_i\ln x_i$ 在 $0\le x_i\le 1$ 时非正；$x_i=0$ 时按约定为 $0$。 -/
theorem xlogx_nonpos (x_i : ℝ) (h0 : 0 ≤ x_i) (h1 : x_i ≤ 1) :
    x_i * Real.log x_i ≤ 0 := by
  rcases eq_or_lt_of_le h0 with (rfl | hpos)
  · simp [Real.log_zero]
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)

/-- 摩尔分数加权和 $\sum_i x_i\ln x_i\le 0$（$x_i\ge0$、$\sum_i x_i=1$）。 -/
theorem x_log_x_sum_nonpos {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) :
    ∑ i, x i * Real.log (x i) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  have hle : x i ≤ 1 := by
    calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    _ = 1 := hsum
  exact xlogx_nonpos _ (hx i) hle

/-- 严格版本：若 $i\ne j$ 且 $x_i>0$、$x_j>0$，则 $x_i+x_j\le1$ 迫使 $x_i<1$、$x_j<1$，
对应两个加项严格为负，故 $\sum_i x_i\ln x_i<0$。 -/
theorem x_log_x_sum_neg {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (i j : Fin n) (hij : i ≠ j)
    (hxi : 0 < x i) (hxj : 0 < x j) :
    ∑ k, x k * Real.log (x k) < 0 := by
  have hpair : x i + x j ≤ 1 := by
    calc x i + x j ≤ ∑ k, x k :=
          Finset.add_le_sum (fun k _ => hx k) (Finset.mem_univ i) (Finset.mem_univ j) hij
    _ = 1 := hsum
  have hxi1 : x i < 1 := by linarith
  have hxj1 : x j < 1 := by linarith
  have htermi : x i * Real.log (x i) < 0 := mul_neg_of_pos_of_neg hxi (Real.log_neg hxi hxi1)
  have htermj : x j * Real.log (x j) < 0 := mul_neg_of_pos_of_neg hxj (Real.log_neg hxj hxj1)
  have hle : ∀ k : Fin n, x k * Real.log (x k) ≤ 0 := by
    intro k
    have hlek : x k ≤ 1 := by
      calc x k ≤ ∑ l, x l := Finset.single_le_sum (fun l _ => hx l) (Finset.mem_univ k)
      _ = 1 := hsum
    exact xlogx_nonpos _ (hx k) hlek
  calc ∑ k, x k * Real.log (x k) < ∑ _k : Fin n, (0 : ℝ) :=
        Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, htermi⟩
    _ = 0 := by simp

/-! ## 物质量形式：提取因子 $N$ -/

/-- 摩尔分数归一：$\sum_i n_i/N = 1$（$N=\sum_i n_i>0$）。 -/
theorem sum_div_totalAmount {n : ℕ} (a : Fin n → ℝ) (hN : 0 < totalAmount a) :
    ∑ i, a i / totalAmount a = 1 := by
  have hN0 : totalAmount a ≠ 0 := ne_of_gt hN
  rw [← Finset.sum_div, show (∑ i, a i) = totalAmount a from rfl, div_self hN0]

/-- 对数和项的因子分解：
$\sum_i n_i\ln x_i = N\sum_i x_i\ln x_i$（$x_i=n_i/N$、$N>0$）。 -/
theorem mixLogSum_eq_mul_sum {n : ℕ} (a : Fin n → ℝ) (hN : 0 < totalAmount a) :
    mixLogSum a
      = totalAmount a * ∑ i, (a i / totalAmount a) * Real.log (a i / totalAmount a) := by
  rw [mixLogSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a i * Real.log (a i / totalAmount a)
    = totalAmount a * (a i / totalAmount a * Real.log (a i / totalAmount a))
  rw [← mul_assoc, mul_comm (totalAmount a) (a i / totalAmount a),
    div_mul_cancel₀ _ (ne_of_gt hN)]

/-- $\Delta_{mix}S$ 与 $\Delta_{mix}G$ 共用的核：$S(a)=\sum_i n_i\ln x_i\le 0$。 -/
theorem mixLogSum_nonpos {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hN : 0 < totalAmount a) :
    mixLogSum a ≤ 0 := by
  rw [mixLogSum_eq_mul_sum a hN]
  have hfrac : (∑ i, a i / totalAmount a) = 1 := sum_div_totalAmount a hN
  have hmain : (∑ i, (a i / totalAmount a) * Real.log (a i / totalAmount a)) ≤ 0 :=
    x_log_x_sum_nonpos (fun i => a i / totalAmount a) (fun i => div_nonneg (ha i) hN.le)
      hfrac
  exact mul_nonpos_of_nonneg_of_nonpos hN.le hmain

/-- 严格版本：至少两个组元有非零物质的量时 $S(a)<0$。 -/
theorem mixLogSum_neg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hN : 0 < totalAmount a) (i j : Fin n) (hij : i ≠ j)
    (hai : 0 < a i) (haj : 0 < a j) :
    mixLogSum a < 0 := by
  rw [mixLogSum_eq_mul_sum a hN]
  have hfrac : (∑ i, a i / totalAmount a) = 1 := sum_div_totalAmount a hN
  have hmain : (∑ k, (a k / totalAmount a) * Real.log (a k / totalAmount a)) < 0 :=
    x_log_x_sum_neg (fun k => a k / totalAmount a) (fun k => div_nonneg (ha k) hN.le)
      hfrac i j hij
      (div_pos hai hN) (div_pos haj hN)
  exact mul_neg_of_pos_of_neg hN hmain

/-! ## 三个混合量 -/

/-- **主定理**：Theory Card 的混合热力学结论成立（见 `Statements.Statement`）。 -/
theorem statement_holds : Statement := by
  intro n sys a ha hR hT hN
  have hS := mixLogSum_nonpos a ha hN
  refine ⟨?_, ?_, ?_⟩
  · rw [deltaMixEnthalpy, deltaMixGibbs, deltaMixEntropy]
    ring
  · rw [deltaMixEntropy, neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hR.le hS)
  · rw [deltaMixGibbs]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hR.le hT.le) hS

/-- 主定理的逐点形式，便于引用。 -/
theorem mixing_enthalpy_zero (n : ℕ) (sys : Parameters) (a : Fin n → ℝ) :
    deltaMixEnthalpy sys a = 0 := by
  rw [deltaMixEnthalpy, deltaMixGibbs, deltaMixEntropy]
  ring

/-- 混合熵非负：$\Delta_{mix}S=-R\sum_i n_i\ln x_i\ge 0$。 -/
theorem mixing_entropy_nonneg (n : ℕ) (sys : Parameters) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hR : 0 < sys.R) (hN : 0 < totalAmount a) :
    0 ≤ deltaMixEntropy sys a := by
  rw [deltaMixEntropy, neg_mul]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hR.le (mixLogSum_nonpos a ha hN))

/-- 混合 Gibbs 自由能非正：$\Delta_{mix}G=RT\sum_i n_i\ln x_i\le 0$。 -/
theorem mixing_gibbs_nonpos (n : ℕ) (sys : Parameters) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hR : 0 < sys.R) (hT : 0 < sys.T) (hN : 0 < totalAmount a) :
    deltaMixGibbs sys a ≤ 0 := by
  rw [deltaMixGibbs]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hR.le hT.le)
    (mixLogSum_nonpos a ha hN)

/-- 严格版本（Card：至少两种初始组元均有非零物质的量时，混合熵严格为正）。 -/
theorem mixing_entropy_pos (n : ℕ) (sys : Parameters) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hR : 0 < sys.R) (hN : 0 < totalAmount a)
    (i j : Fin n) (hij : i ≠ j) (hai : 0 < a i) (haj : 0 < a j) :
    0 < deltaMixEntropy sys a := by
  rw [deltaMixEntropy, neg_mul]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hR (mixLogSum_neg a ha hN i j hij hai haj))

/-- 严格版本（Card：同样条件下，混合 Gibbs 自由能严格为负）。 -/
theorem mixing_gibbs_neg (n : ℕ) (sys : Parameters) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hR : 0 < sys.R) (hT : 0 < sys.T) (hN : 0 < totalAmount a)
    (i j : Fin n) (hij : i ≠ j) (hai : 0 < a i) (haj : 0 < a j) :
    deltaMixGibbs sys a < 0 := by
  rw [deltaMixGibbs]
  exact mul_neg_of_pos_of_neg (mul_pos hR hT) (mixLogSum_neg a ha hN i j hij hai haj)

/-! ## Raoult 定律 -/

/-- **Raoult 定律**：理想溶液与理想蒸气在化学平衡下给出 $p_i = x_i\, p_i^*$。

假设（即 Card 中「化学平衡」「与理想蒸气平衡」的字面形式化）：
* `heq`  组元 $i$ 在溶液与蒸气间的化学平衡
  $\mu_i^*+RT\ln x_i=\mu_i^{\circ}+RT\ln p_i$；
* `href` 纯组元参考态 $\mu_i^*=\mu_i^{\circ}+RT\ln p_i^*$。

`0 < sys.R`、`0 < sys.T` 是约去因子 $RT$ 所需；`0 < x_i`、`0 < p_i`、
`0 < p_i^*` 是对数与除法有定义所需的非退化条件。 -/
theorem raoult_law (sys : Parameters) {n : ℕ} (i : Fin n)
    (muStar mu0 pStar p x : Fin n → ℝ)
    (hR : 0 < sys.R) (hT : 0 < sys.T)
    (hxi : 0 < x i) (hpi : 0 < p i) (hpsi : 0 < pStar i)
    (heq : chemPotentialIdeal sys muStar x i = chemPotentialVaporIdeal sys mu0 p i)
    (href : muStar i = chemPotentialVaporIdeal sys mu0 pStar i) :
    p i = x i * pStar i := by
  have hRT : 0 < sys.R * sys.T := mul_pos hR hT
  simp only [chemPotentialIdeal, chemPotentialIdealAt, chemPotentialVaporIdeal,
    chemPotentialVaporIdealAt] at heq href
  -- 平衡式减参考式：RT ln x_i = RT (ln p_i - ln pStar_i)
  have h1 : sys.R * sys.T * Real.log (x i)
      = sys.R * sys.T * (Real.log (p i) - Real.log (pStar i)) := by
    linarith
  have h2 : Real.log (x i) = Real.log (p i / pStar i) := by
    rw [Real.log_div (ne_of_gt hpi) (ne_of_gt hpsi)]
    exact mul_left_cancel₀ (ne_of_gt hRT) h1
  have h3 : x i = p i / pStar i := by
    rw [← Real.exp_log (div_pos hpi hpsi), ← h2, Real.exp_log hxi]
  rw [h3, div_mul_cancel₀ _ (ne_of_gt hpsi)]

end

end Raoult
