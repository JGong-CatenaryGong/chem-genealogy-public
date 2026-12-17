import Proofs

/-!
# ChemRelation — theory document
-/

namespace ChemRelation

/-- The relation result together with its concrete witness. -/
def bundle : Prop := ResultStatement ∧ witnessStatement

theorem bundle_proof : bundle := ⟨Result, witness⟩

def theory_summary : String :=
  "关系结论（conditionalComposition）：左端 Russell–Saunders 谱项用二倍角动量 `tL=2L, tS=2S` 枚举 " ++
  "允许的 `tJ=|tL−tS|+2n`（`n≤min tL tS`，共 `min tL tS + 1` 个）并证明态数守恒 " ++
  "`∑(2J+1)=(2L+1)(2S+1)`。把右端 Landé 项 `termOf tL tS` 的实量子数取为 `L=tL/2, S=tS/2`，" ++
  "其允许能级阶梯 `J_n=|L−S|+n` 与 LS 的 `tJ` 精确对应：`2J_n=|tL−tS|+2n`，" ++
  "`AllowedLevel n ↔ n≤min tL tS`，能级数相等。于是 LS 的态数恒等式成为 Landé 多重态权 " ++
  "`2J_n+1` 的求和恒等式 `∑_n(2J_n+1)=(2L+1)(2S+1)`，并与 kernel 配分函数 `partitionFunction` 一致。" ++
  "把权 `2J_n+1` 与 Landé 一阶自旋–轨道能量 `(A/2)[J_n(J_n+1)−L(L+1)−S(S+1)]` 相乘求和，" ++
  "由加权二阶矩恒等式得重心定理 `∑_n(2J_n+1)E_{SO}=0`（谱项总简并度 `(2L+1)(2S+1)` 加权下的一阶" ++
  "自旋–轨道位移为零）；把 Landé 的间隔规则 `E_{n+1}−E_n=A J_{n+1}` 求和得望远镜等式 " ++
  "`∑_{n<min tL tS} A J_{n+1}=E_{last}−E_{first}`。以上以“弱自旋–轨道、单一 LS 谱项、固定 L,S、无混合”" ++
  "为前提；强 jj 耦合、高阶修正与谱项混合会破坏间隔规则与重心定理，属候选空间之外。 / Relation " ++
  "(conditionalComposition): the left Russell–Saunders term enumerates the allowed doubled total angular " ++
  "momenta `tJ=|tL−tS|+2n` (`n≤min tL tS`, `min tL tS+1` values) and proves the state-count identity " ++
  "`∑(2J+1)=(2L+1)(2S+1)`. Instantiating the right Landé term `termOf tL tS` with real quantum numbers " ++
  "`L=tL/2, S=tS/2`, its allowed ladder `J_n=|L−S|+n` matches the LS `tJ` values exactly: " ++
  "`2J_n=|tL−tS|+2n`, `AllowedLevel n ↔ n≤min tL tS`, and the level counts agree. Hence the LS state-count " ++
  "identity becomes the sum identity `∑_n(2J_n+1)=(2L+1)(2S+1)` for the Landé multiplet weights `2J_n+1`, " ++
  "consistent with the kernel partition function `partitionFunction`. Weighting the Landé first-order " ++
  "spin–orbit energies `(A/2)[J_n(J_n+1)−L(L+1)−S(S+1)]` by `2J_n+1` and summing, the weighted second-moment " ++
  "identity gives the centre-of-gravity theorem `∑_n(2J_n+1)E_{SO}=0` (the total-degeneracy-weighted " ++
  "first-order spin–orbit shift of the term vanishes); summing the Landé interval rule " ++
  "`E_{n+1}−E_n=A J_{n+1}` gives the telescoping identity `∑_{n<min tL tS} A J_{n+1}=E_{last}−E_{first}`. " ++
  "All of this presupposes weak spin–orbit coupling, a single LS term, fixed L,S and no mixing; strong jj " ++
  "coupling, higher-order corrections and term mixing break the interval rule and the centre-of-gravity " ++
  "theorem and lie outside the candidate space."

end ChemRelation
