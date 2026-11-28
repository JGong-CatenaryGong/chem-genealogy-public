/-
Rehm–Weller 方程（TH-000041）的公理与陈述审计。

本文件只做诊断输出（`#print axioms` / `#check`），不引入任何新定理。
要求：每条主定理的公理依赖只能是 `propext`、`Classical.choice`、
`Quot.sound` 三者之一或其子集，不得出现占位符公理。
-/
import Theory

-- 主定理：方程按 Theory Card 的表述成立
#print axioms RehmWeller.statement_holds
#print axioms RehmWeller.rehmWeller_equation
-- 库仑功项的正性
#print axioms RehmWeller.coulombWork_pos
-- 两个代数改写
#print axioms RehmWeller.deltaG_eq_zero_iff
#print axioms RehmWeller.exergonic_iff
-- 非平凡性检查
#print axioms RehmWeller.pair_nonempty
#print axioms RehmWeller.statement_witness
#print axioms RehmWeller.coulombWork_pos_example
#print axioms RehmWeller.coulombWork_not_identically_zero
#print axioms RehmWeller.exists_negative_deltaG
#print axioms RehmWeller.exists_positive_deltaG
#print axioms RehmWeller.deltaG_not_identically_zero
#print axioms RehmWeller.coulomb_effect_nontrivial
#print axioms RehmWeller.zero_iff_witness
#print axioms RehmWeller.exergonic_witness

-- 陈述本身与主定理的签名
#check RehmWeller.Statement
#check RehmWeller.statement_holds
#check RehmWeller.deltaG
#check RehmWeller.coulombWork
