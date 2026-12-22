import Definitions
import Statements
import Proofs

/-!
# Wick's theorem for finitely many fermionic modes

This artifact formalizes the fermionic Wick theorem for the canonical
anticommutation algebra with a physical vacuum. The main results are:

* `WICK.wick_identity`: the full operator Wick expansion over all partial matchings;
* `WICK.vacuum_wick` and `WICK.vacuum_wick_perfect`: the vacuum expectation as a
  sum over perfect matchings;
* `WICK.vacuum_wick_odd`: odd-length vacuum expectations vanish;
* `WICK.expect_ann_cre`: the elementary contraction `⟨0| a_i a_j† |0⟩ = δ_ij`;
* `WICK.witness_vacuum_contraction`, `WICK.witness_wick_pair`,
  `WICK.witness_odd_vacuum`: a concrete one-mode 2×2 matrix model witnessing
  non-triviality.

# 有限个费米子模式的 Wick 定理

本工件形式化正则反对易代数及其物理真空中的费米子 Wick 定理。主要结果包括：

* `WICK.wick_identity`：对所有部分匹配的完整算符 Wick 展开；
* `WICK.vacuum_wick` 与 `WICK.vacuum_wick_perfect`：写为完美匹配求和的真空期望；
* `WICK.vacuum_wick_odd`：奇数长度算符串的真空期望为零；
* `WICK.expect_ann_cre`：基本收缩 `⟨0| a_i a_j† |0⟩ = δ_ij`；
* `WICK.witness_vacuum_contraction`、`WICK.witness_wick_pair`、
  `WICK.witness_odd_vacuum`：一个具体的单模式 2×2 矩阵模型，见证非平凡性。
-/
