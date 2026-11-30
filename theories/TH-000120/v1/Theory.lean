/-
理想溶液、Raoult 定律与混合热力学（TH-000120）的形式化入口。

Theory Card 的中文表述：

  「恒温恒压理想溶液中，任一组元 $i$ 均满足 $\mu_i=\mu_i^*+RT\ln x_i$，其中
  $x_i\ge0$ 且 $\sum_i x_i=1$。若蒸气理想，化学平衡给出 $p_i=x_i p_i^*$。由纯组元
  形成溶液时，$\Delta_{mix}H=0$、$\Delta_{mix}S=-R\sum_i n_i\ln x_i\ge0$、
  $\Delta_{mix}G=RT\sum_i n_i\ln x_i\le0$，并约定 $0\ln0=0$。当至少两种初始组元
  均有非零物质的量时，混合熵严格为正、混合 Gibbs 自由能严格为负。」

层次：

  Definitions.lean           `Parameters`、`MoleFractions`、`chemPotentialIdeal`、
                             `chemPotentialVaporIdeal`、`RaoultLaw`、`totalAmount`、
                             `mixLogSum`、三个混合量；
  Statements.lean            Theory Card 的待证陈述 `Statement`；
  Proofs/Main.lean           主定理 `statement_holds`、混合量定理与 `raoult_law`；
  Proofs/Nontriviality.lean  非空性 / 非平凡性检查；
  Proofs/Audit.lean          公理与陈述审计（只做诊断输出）；
  Theory.lean                本文件：汇总并给出正式表述。

公理纪律：只允许 `propext`、`Classical.choice`、`Quot.sound`；
全部证明闭合，不含占位符证明，不含项目自定义公理，
不使用编译期求值捷径，不使用低层不安全特性。
审计结果见 `Proofs/Audit.lean` 与本仓库的 `selfcheck.log`。
-/
import Statements
import Proofs

namespace Raoult

noncomputable section

/-- **理想溶液混合热力学**：Theory Card 所陈述的正面表述。

这是 `Statement` 的一个证毕实例（等价于 `Proofs/Main.lean` 中的
`statement_holds`），在此重新陈述一遍，使入口文件自带完整的正式命题。 -/
theorem raoult_statement : Statement :=
  statement_holds

/-- 逐点形式：对每个组元数、每个体系与每个合法物质的量向量，
Card 的三个结论（焓为零、熵非负、Gibbs 非正）同时成立。 -/
theorem raoult_statement_pointwise (n : ℕ) (sys : Parameters) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hR : 0 < sys.R) (hT : 0 < sys.T) (hN : 0 < totalAmount a) :
    deltaMixEnthalpy sys a = 0 ∧ 0 ≤ deltaMixEntropy sys a ∧ deltaMixGibbs sys a ≤ 0 :=
  statement_holds n sys a ha hR hT hN

/-- **Raoult 定律**：理想溶液与理想蒸气在化学平衡下给出 $p_i = x_i p_i^*$
（假设与推导见 `Proofs/Main.lean` 的 `raoult_law`）。 -/
theorem raoult_law_holds (sys : Parameters) {n : ℕ} (i : Fin n)
    (muStar mu0 pStar p x : Fin n → ℝ)
    (hR : 0 < sys.R) (hT : 0 < sys.T)
    (hxi : 0 < x i) (hpi : 0 < p i) (hpsi : 0 < pStar i)
    (heq : chemPotentialIdeal sys muStar x i = chemPotentialVaporIdeal sys mu0 p i)
    (href : muStar i = chemPotentialVaporIdeal sys mu0 pStar i) :
    p i = x i * pStar i :=
  raoult_law sys i muStar mu0 pStar p x hR hT hxi hpi hpsi heq href

/-- 主定理的非平凡性检查：在参考体系（$R=T=1$）与等摩尔两元见证（$n_1=n_2=1$）处，
三个结论同时成立且两个不等式严格（熵为正、Gibbs 为负）。 -/
theorem statement_nonvacuous :
    deltaMixEnthalpy referenceSystem witnessAmounts = 0
      ∧ 0 < deltaMixEntropy referenceSystem witnessAmounts
      ∧ deltaMixGibbs referenceSystem witnessAmounts < 0 :=
  statement_witness

end

end Raoult
