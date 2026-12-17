import Proofs

/-!
# 关系理论：线性扫描 Landau–Zener 交叉 × 紧致域锥形交叉缝可达性
# Relation theory: linear-sweep Landau–Zener crossing × conical-intersection seam accessibility in a compact confined domain

【中文】本关系工件比较 TH-000253 v1（AIEDYN，非绝热穿越与漏斗动力学）与
TH-000235 v1（CISEAM，紧致约束域中的锥形交叉缝可达性），候选空间记录在
`report.json`。

主声明 `ChemRelation.Result` 在显式线性扫描实现
`Q=ℝ`、`a(q)=αq/2`、`b(q)=V`、`d(q)=-αq/2` 下证明：
右端 CI 缝为空、紧致域 `D` 上绝热能隙有统一严格正下界（`CISEAM.exists_pos_gap_of_seam_disjoint`），
以及左端 Landau–Zener 指数与漏斗风险率通过交叉点能隙 `ΔE(0)=2|V|` 相连：
`γ=π ΔE(0)²/(2ħ|α|)`、`k_f=ν(1-exp(-(π ΔE(0)²/(2ħ|α|))))>0`。

[English] This relation artifact compares TH-000253 v1 (AIEDYN, nonadiabatic crossing
and funnel dynamics) with TH-000235 v1 (CISEAM, conical-intersection seam accessibility
in a compact confined domain); the candidate space is recorded in `report.json`.

The main declaration `ChemRelation.Result` proves in the explicit linear-sweep realization
`Q=ℝ`, `a(q)=αq/2`, `b(q)=V`, `d(q)=-αq/2` that the right CI seam is empty, the adiabatic
gap has a uniform strictly positive lower bound on the compact domain `D`
(`CISEAM.exists_pos_gap_of_seam_disjoint`), and the left Landau–Zener exponent and funnel
hazard connect through the crossing gap `ΔE(0)=2|V|`:
`γ=π ΔE(0)²/(2ħ|α|)`, `k_f=ν(1-exp(-(π ΔE(0)²/(2ħ|α|))))>0`.
-/
