/-
TH-000137 — Bateman Decay-Chain Equation and Matrix-Exponential Solution (BATEMAN)

Root module.  The primary theorem `Bateman.bateman_residue_solution` proves that the
Bateman residue sum for the `(i+2)`-nd member of a simple unit-branching decay chain,
`N_1(0) · ∏_{j≤i} λ_j · ∑_{k≤i+1} e^{-λ_k t} / ∏_{j≠k} (λ_j - λ_k)`, satisfies the chain
balance equation `Ṅ_{i+2} = λ_{i+1} N_{i+1} - λ_{i+2} N_{i+2}` and the initial condition
`N_{i+2}(0) = 0`, assuming the decay constants involved are distinct and positive.

The companion theorem `Bateman.bateman_matrix_exp` proves the matrix-exponential statement:
with the lower bidiagonal matrix `A` (diagonal `-λ_i`, subdiagonal `λ_{i-1}`) the flow
`t ↦ exp(t A) N(0)` satisfies `Ṅ = A N` and starts at `N(0)`.  This statement needs no
distinctness, which formalizes the card's remark that the matrix exponential remains valid
when decay constants coincide.  `Bateman.bateman_first_species` records the empty-product
case `N_1(t) = N_1(0) e^{-λ_1 t}`, and `Bateman.alternating_sum_vanish` records the
vanishing of the alternating residue sum at `t = 0` for `n > 1`.

理论卡编号 TH-000137 —— Bateman 衰变链方程与矩阵指数解（BATEMAN），根模块。

主定理 `Bateman.bateman_residue_solution` 证明：对简单单位分支衰变链的第 `i+2` 个成员，
Bateman 留数求和 `N_1(0) · ∏_{j≤i} λ_j · ∑_{k≤i+1} e^{-λ_k t} / ∏_{j≠k} (λ_j - λ_k)`
满足链式平衡方程 `Ṅ_{i+2} = λ_{i+1} N_{i+1} - λ_{i+2} N_{i+2}`，且初值
`N_{i+2}(0) = 0`，其中涉及的衰变常数互异且为正。

伴随定理 `Bateman.bateman_matrix_exp` 证明矩阵指数陈述：对下双对角矩阵 `A`（对角元
`-λ_i`、次对角元 `λ_{i-1}`），轨迹 `t ↦ exp(t A) N(0)` 满足 `Ṅ = A N` 且初值为
`N(0)`。该陈述不要求衰变常数互异，因而形式化了卡片中“矩阵指数形式在衰变常数相等的
极限下仍然成立”的论述。`Bateman.bateman_first_species` 给出空积情形
`N_1(t) = N_1(0) e^{-λ_1 t}`，`Bateman.alternating_sum_vanish` 给出 `n > 1` 时
交错留数求和于 `t = 0` 处为零。
-/

import Statements
import Proofs.Nontriviality
