import Proofs

/-!
# ChemRelation — theory document
-/

namespace ChemRelation

/-- The relation result together with its concrete witness. -/
def bundle : Prop := ResultStatement ∧ witnessStatement

theorem bundle_proof : bundle := ⟨Result, witness⟩

def theory_summary : String :=
  "关系结论（mathematicalCoincidence）：两端理论各自用一个无量纲参数刻画非负强度——左端 " ++
  "Franck–Condon 权重 `P_v = e^{−S}S^v/v!`（离散指标 `v : ℕ`），右端 Fano 线型 " ++
  "`F_q(ε) = D²(q+ε)²/(1+ε²)`（连续约化能量 `ε`）。两者共同的结构是“强度 = 振幅平方”：" ++
  "`P_v = a_v²`（`a_v = e^{−S/2}√(S^v/v!)`，`S≥0`），`F_q(ε) = D² b_q(ε)²`（`b_q(ε)=(q+ε)/√(1+ε²)`）。" ++
  "归一化语义不同：泊松振幅构成 ℓ² 归一化族 `∑_v a_v² = 1`，均值与方差都等于 `S`；Fano 振幅满足 " ++
  "Cauchy–Schwarz 界 `b_q(ε)² ≤ 1+q²`，`q≠0` 时在 `ε=1/q` 唯一取到极大 `1+q²`，`q=0` 时对每个有限 " ++
  "`ε` 严格小于 `1`（无有限极大）。退化极限也同形：`S=0` 给出 `v=0` 处的点质量，`q=0` 给出对称反共振。" ++
  "但两端并非同一归一化：`b_2(1/2)² = 5 > 1` 而泊松权重恒 `≤ 1`，故不存在把 `S` 与 `q` 同一化的参数映射，" ++
  "关系只是“平方振幅 + 单参数 + 退化极限”的代数巧合。 / Relation (mathematicalCoincidence): each " ++
  "endpoint describes a nonnegative intensity with one dimensionless parameter — the left Franck–Condon " ++
  "weight `P_v = e^{−S}S^v/v!` on the discrete index `v : ℕ`, the right Fano lineshape " ++
  "`F_q(ε) = D²(q+ε)²/(1+ε²)` on the continuous reduced energy `ε`. Their shared structure is " ++
  "'intensity = amplitude squared': `P_v = a_v²` (`a_v = e^{−S/2}√(S^v/v!)`, `S≥0`) and " ++
  "`F_q(ε) = D² b_q(ε)²` (`b_q(ε)=(q+ε)/√(1+ε²)`). The normalisations differ: the Poisson amplitudes " ++
  "form an ℓ²-normalised family `∑_v a_v² = 1` whose mean and variance both equal `S`; the Fano " ++
  "amplitude obeys the Cauchy–Schwarz bound `b_q(ε)² ≤ 1+q²`, attained uniquely at `ε=1/q` when " ++
  "`q≠0`, while for `q=0` it is strictly below `1` at every finite `ε` (no finite maximum). The " ++
  "degenerate limits also match in form: `S=0` gives a point mass at `v=0`, and `q=0` gives the " ++
  "symmetric antiresonance. But the normalisations are not the same: `b_2(1/2)² = 5 > 1` while every " ++
  "Poisson weight is `≤ 1`, so no identification of `S` with `q` exists; the relation is an algebraic " ++
  "coincidence of 'squared amplitude + one parameter + degenerate limit'."

end ChemRelation
