import Proofs

/-!
# 关系层：入口 / Relation layer: entry module

RABI（驱动二能级，`ħ = 1`）⇄ JC（共振腔量子电动力学）的 `limitDegeneracy` 关系：
把右理论第 `n` 个子空间的耦合能识别为左理论的 Rabi 角频率 `Ω = 2g√(n+1)` 后，
布居振荡、周期、完全转移时刻逐点一致，真空通道 `n = 0` 给出非零的 `Ω = 2g`。
The `limitDegeneracy` relation: identifying the right coupling energy on the
`n`-th subspace with the left Rabi angular frequency `Ω = 2g√(n+1)` makes the
population oscillations, period and complete-transfer time agree pointwise,
with the vacuum channel `n = 0` giving the nonzero `Ω = 2g`.
-/

set_option maxHeartbeats 800000

namespace ChemRelation

/-- 关系摘要：主命题对每个 `(ħ, g, n)` 成立。 / Summary: the main proposition for every `(ħ, g, n)`. -/
theorem theory_summary (hbar g : ℝ) (n : ℕ) : Result hbar g n :=
  Result_proof hbar g n

/-- 装配：参数映射与动力学对应同时给出。 / Assembly of the parameter map and the dynamical correspondence. -/
theorem composed_bundle (hbar g : ℝ) (n : ℕ) (hg : 0 < g) (hh : 0 < hbar) :
    JC.spectralSplitting hbar g n = effRabi hbar g n ∧
    (∀ t, RABI.excitedProbability 0 (effRabiUnit g n) t = JC.groundProb g n t) ∧
    JC.groundProb g n (Real.pi / effRabiUnit g n) = 1 :=
  ⟨(Result_proof hbar g n).1, (Result_proof hbar g n).2 hh hg |>.1,
    (Result_proof hbar g n).2 hh hg |>.2.1⟩

end ChemRelation
