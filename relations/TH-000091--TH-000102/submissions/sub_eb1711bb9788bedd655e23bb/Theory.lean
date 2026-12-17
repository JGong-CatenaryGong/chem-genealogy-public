import Proofs

/-!
# ChemRelation — theory document
-/

namespace ChemRelation

/-- The relation result together with its concrete witness. -/
def bundle : Prop := ResultStatement ∧ witnessStatement

theorem bundle_proof : bundle := ⟨Result, witness⟩

def theory_summary : String :=
  "关系结论（conditionalComposition）：两端都含一个“沿一维演化参数的两通道平衡”结构，" ++
  "并有相同的代数后果——导数相消 ⇒ 线性不变量：若 `P₁' = R` 且 `P₂' = −R`，则 `P₁ + P₂` 沿参数恒定" ++
  "（`common_invariant`）。左端 Rabi 二能级实例：取 `P_g = 1 − P_e`，则 `P_e' = rabiExchangeRate`、" ++
  "`P_g' = −rabiExchangeRate`（`rabi_exchange_deriv` 由链式法则对 `sin²(Ω_R t/2)` 求导并用倍角公式），" ++
  "故 `P_e + P_g = 1` 是守恒量；同时 `P_e(t)` 周期为 `2π/Ω_R`、转移振幅 `Ω²/(Δ²+Ω²) ≤ 1` 且共振 `Δ=0` 时" ++
  "在 `Ωt=π` 达到 1。右端 Manley–Rowe 实例：耦合波关系 `Φ₁'=Φ₂'=−Φ₃'` 正好给出两对两通道平衡 " ++
  "`(Φ₁,Φ₃)`、`(Φ₂,Φ₃)`（同为速率 `R`），从而 `Φ₁+Φ₃`、`Φ₂+Φ₃`、`Φ₁−Φ₂` 沿 `z` 恒定（`manley_balance`、" ++
  "`manley_invariants`，复用右端定理）；再加频率匹配 `ω₃=ω₁+ω₂` 得总光强守恒（`manley_energy`）。" ++
  "两端不变量均非平凡（`nontrivial_exchange`：RABI 激发概率从 0 变到 1；MANLEY 测试剖面 `z,z,−z` 变化而 " ++
  "`Φ₁+Φ₃=0` 恒定）。但这不是动力学等价：Rabi 的二通道交换是周期振荡、概率有界且仅共振达满反转，Manley–Rowe " ++
  "是三通道一阶耦合波、斜率 `R(z)` 不受限、总光强守恒另需频率匹配；通道数与归一化（概率 vs 光子通量）也不同，" ++
  "故不存在把 `(Δ,Ω,t)` 映射到 `(ω₁,ω₂,ω₃,R,z)` 的动力学同一。 / Relation (conditionalComposition): both " ++
  "endpoints contain a 'two-channel balance along a one-dimensional evolution parameter' with the same " ++
  "algebraic consequence — canceling derivatives imply a linear invariant: if `P₁' = R` and `P₂' = −R` then " ++
  "`P₁ + P₂` is constant along the parameter (`common_invariant`). Left Rabi two-level instance: with " ++
  "`P_g = 1 − P_e` one has `P_e' = rabiExchangeRate` and `P_g' = −rabiExchangeRate` (`rabi_exchange_deriv`, " ++
  "differentiating `sin²(Ω_R t/2)` by the chain rule and the double-angle formula), so `P_e + P_g = 1` is " ++
  "conserved; meanwhile `P_e(t)` has period `2π/Ω_R`, transfer amplitude `Ω²/(Δ²+Ω²) ≤ 1`, attaining 1 at " ++
  "`Ωt=π` on resonance `Δ=0`. Right Manley–Rowe instance: the coupled-wave relations `Φ₁'=Φ₂'=−Φ₃'` give " ++
  "exactly the two two-channel balances `(Φ₁,Φ₃)` and `(Φ₂,Φ₃)` (both with rate `R`), so `Φ₁+Φ₃`, `Φ₂+Φ₃`, " ++
  "`Φ₁−Φ₂` are constant in `z` (`manley_balance`, `manley_invariants`, reusing the right theorems); with the " ++
  "additional frequency matching `ω₃=ω₁+ω₂` the total intensity is conserved (`manley_energy`). The invariants " ++
  "are nontrivial on both sides (`nontrivial_exchange`: the Rabi excited probability moves from 0 to 1; the " ++
  "MANLEY test profiles `z,z,−z` vary while `Φ₁+Φ₃=0` is constant). This is not dynamical equivalence: the " ++
  "Rabi two-channel exchange is periodic and bounded with full inversion only at resonance, while Manley–Rowe " ++
  "is a three-channel first-order coupled-wave system with an unconstrained slope `R(z)` and total-intensity " ++
  "conservation requiring frequency matching; the channel counts and normalisations (probabilities vs photon " ++
  "fluxes) also differ, so no dynamical identification mapping `(Δ,Ω,t)` to `(ω₁,ω₂,ω₃,R,z)` exists."

end ChemRelation
