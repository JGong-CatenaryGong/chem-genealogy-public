/-
理想溶液、Raoult 定律与混合热力学（TH-000120）的非空性 / 非平凡性检查层。

这一层证明前面的定义与定理**不是空洞成立**的：

1. **类型非空**：`MoleFractions (n+1)` 非空（纯组元向量 `pureFractions`），
   两元等摩尔向量 `equalFractions` 合法；
2. **严格不等式可达**：在参考体系（$R=T=1$）与等摩尔两元混合物（$n_1=n_2=1$）处，
   对数和 $S = 2\ln(1/2) = -2\ln 2 < 0$，故混合熵严格为正、混合 Gibbs 自由能严格
   为负（`witness_entropy_pos`、`witness_gibbs_neg`），而混合焓为零
   （`witness_enthalpy_zero`）——三个 Card 结论同时取到，且不等式是严格的；
3. **核心引理非平凡**：`x_log_x_sum_neg` 在两元等摩尔组成处给出严格负值；
4. **Raoult 定律非平凡**：存在具体的五元组 $(x, p, p^*, \mu^*, \mu^{\circ})$ 满足
   全部假设且 $p_i = x_i p_i^*$ 成立（`raoult_witness`）；
5. **主陈述可达**：`statement_holds` 与见证 `statement_witness` 给出 `Statement`
   的一个取到严格不等式的实例。

`referenceSystem`（$R=T=p=1$）与 `witnessAmounts`（$n_1=n_2=1$）的数值只用于
见证，不构成任何物理主张。
-/
import Proofs.Main

namespace Raoult

noncomputable section

/-- 参考体系：$R = T = p = 1$（仅用于非平凡性见证，不对应真实体系）。 -/
def referenceSystem : Parameters where
  R := 1
  T := 1
  p := 1

/-- 参考物质的量向量：两组元各 $1$。 -/
def witnessAmounts : Fin 2 → ℝ := fun _ => 1

/-- 见证物质的量非负。 -/
theorem witnessAmounts_nonneg : ∀ i, 0 ≤ witnessAmounts i := fun _ => zero_le_one

/-- 见证总量 $N = 2 > 0$。 -/
theorem witness_totalAmount : totalAmount witnessAmounts = 2 := by
  rw [totalAmount, Fin.sum_univ_two]
  show (1:ℝ) + 1 = 2
  norm_num

/-- $\ln 2 > 0$。 -/
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- $\ln(1/2) = -\ln 2$。 -/
theorem log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

/-- 见证处的对数和：$S = 2\ln(1/2) = -2\ln 2$。 -/
theorem witness_mixLogSum : mixLogSum witnessAmounts = -2 * Real.log 2 := by
  rw [mixLogSum, witness_totalAmount, Fin.sum_univ_two]
  change (1:ℝ) * Real.log ((1:ℝ) / 2) + (1:ℝ) * Real.log ((1:ℝ) / 2)
    = -2 * Real.log 2
  rw [log_half]
  ring

/-- 见证：混合焓为零。 -/
theorem witness_enthalpy_zero : deltaMixEnthalpy referenceSystem witnessAmounts = 0 :=
  mixing_enthalpy_zero _ _ _

/-- 见证：混合熵严格为正（$\Delta_{mix} S = 2\ln 2 > 0$）。 -/
theorem witness_entropy_pos : 0 < deltaMixEntropy referenceSystem witnessAmounts := by
  rw [deltaMixEntropy, witness_mixLogSum]
  have h : (0:ℝ) < 2 * Real.log 2 := mul_pos (by norm_num) log_two_pos
  show 0 < -(1:ℝ) * (-2 * Real.log 2)
  linarith

/-- 见证：混合 Gibbs 自由能严格为负（$\Delta_{mix} G = -2\ln 2 < 0$）。 -/
theorem witness_gibbs_neg : deltaMixGibbs referenceSystem witnessAmounts < 0 := by
  rw [deltaMixGibbs, witness_mixLogSum]
  have h : (0:ℝ) < 2 * Real.log 2 := mul_pos (by norm_num) log_two_pos
  show (1:ℝ) * (1:ℝ) * (-2 * Real.log 2) < 0
  linarith

/-- 非平凡性核心检查：三个 Card 结论在见证处同时成立，且两个不等式取严格值。 -/
theorem statement_witness :
    deltaMixEnthalpy referenceSystem witnessAmounts = 0
      ∧ 0 < deltaMixEntropy referenceSystem witnessAmounts
      ∧ deltaMixGibbs referenceSystem witnessAmounts < 0 :=
  ⟨witness_enthalpy_zero, witness_entropy_pos, witness_gibbs_neg⟩

/-! ## 摩尔分数类型 -/

/-- 纯组元摩尔分数向量：$x_i = 1$、其余为 $0$（要求 $n \ge 1$）。 -/
def pureFractions {n : ℕ} (i : Fin n) : MoleFractions n where
  x := fun j => if j = i then 1 else 0
  nonneg := fun j => by by_cases h : j = i <;> simp [h]
  sum_one := by
    classical
    simp [Finset.sum_ite_eq, Finset.mem_univ]

/-- 摩尔分数类型非空（任意 $n \ge 1$）。 -/
theorem moleFractions_nonempty (n : ℕ) : Nonempty (MoleFractions (n + 1)) :=
  ⟨pureFractions 0⟩

/-- 两元等摩尔向量：$x_1 = x_2 = 1/2$。 -/
def equalFractions : MoleFractions 2 where
  x := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by
    rw [Fin.sum_univ_two]
    norm_num

/-- 核心严格引理在等摩尔两元组成处给出严格负值：
$\sum_i x_i \ln x_i = \ln(1/2) = -\ln 2 < 0$。 -/
theorem core_strict_witness :
    (∑ i, equalFractions.x i * Real.log (equalFractions.x i)) = -Real.log 2 := by
  rw [Fin.sum_univ_two]
  have hx : ∀ i : Fin 2, equalFractions.x i = 1 / 2 := fun _ => rfl
  rw [hx 0, hx 1, log_half]
  ring

/-- 核心严格引理的严格负值检查：$-\ln 2 < 0$。 -/
theorem core_strict_witness_neg :
    (∑ i, equalFractions.x i * Real.log (equalFractions.x i)) < 0 := by
  rw [core_strict_witness]
  exact neg_lt_zero.mpr log_two_pos

/-! ## Raoult 定律的见证 -/

/-- Raoult 定律的非平凡见证：取 $x_i = p_i = 1/2$、$p_i^* = 1$、
$\mu_i^* = \mu_i^{\circ} = 0$（因 $\ln 1 = 0$，参考态假设成立；
因 $\ln(1/2)$ 两侧相同，平衡假设成立），则 $p_i = x_i p_i^*$。 -/
theorem raoult_witness :
    ∃ (x p pStar muStar mu0 : Fin 2 → ℝ),
      (∀ i, 0 < x i) ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < pStar i)
        ∧ (∀ i, chemPotentialIdeal referenceSystem muStar x i
            = chemPotentialVaporIdeal referenceSystem mu0 p i)
        ∧ (∀ i, muStar i = chemPotentialVaporIdeal referenceSystem mu0 pStar i)
        ∧ (∀ i, p i = x i * pStar i) := by
  refine ⟨fun _ => 1 / 2, fun _ => 1 / 2, fun _ => 1, fun _ => 0, fun _ => 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i
    · simp [chemPotentialIdeal, chemPotentialIdealAt, chemPotentialVaporIdeal,
        chemPotentialVaporIdealAt, referenceSystem, log_half]
    · simp [chemPotentialIdeal, chemPotentialIdealAt, chemPotentialVaporIdeal,
        chemPotentialVaporIdealAt, referenceSystem, log_half]
  · intro i
    fin_cases i <;> simp [chemPotentialVaporIdeal, chemPotentialVaporIdealAt,
      referenceSystem]
  · intro i
    fin_cases i <;> norm_num

/-- Raoult 定律结论在见证处的具体值：$p_0 = 1/2 = (1/2)\cdot 1 = x_0 p_0^*$。 -/
theorem raoult_witness_value :
    (fun _ : Fin 2 => 1 / 2 : Fin 2 → ℝ) 0
      = (fun _ : Fin 2 => 1 / 2 : Fin 2 → ℝ) 0 * (fun _ : Fin 2 => 1 : Fin 2 → ℝ) 0 := by
  norm_num

end

end Raoult
