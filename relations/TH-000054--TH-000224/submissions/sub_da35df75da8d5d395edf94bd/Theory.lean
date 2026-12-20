import Proofs

/-!
# ChemRelation — theory document

`mathematicalCoincidence` between TH-000054 (LCAO molecular-orbital theory)
and TH-000224 (excited-state SCF squared-gradient minimization).

Both endpoints formulate stationarity as vanishing of a finite real
first-variation vector: the LCAO dual-test stationarity
`∀ w, ∑ μ, w μ r μ = 0` is equivalent to `r = 0`, while the SGM squared
gradient `∑ i, G_i²` vanishes exactly at `G = 0`. The shared form is the
zero-vector/sum-of-squares algebra; the parameter spaces differ.
-/

namespace ChemRelation

/-- Bundle of the relation results and the concrete witness. -/
structure Bundle where
  result : ResultStatement
  witness : witnessStatement

/-- All fields are supplied by checked theorems in `Proofs.lean`. -/
def bundle : Bundle :=
  { result := Result
    witness := witness }

/-- Bilingual summary of the proved coincidence and its boundary. -/
def theory_summary : String :=
  "证明 `mathematicalCoincidence`：两端都把驻点性写成有限实向量的一阶变分为零。" ++
  "左端 TH-000054 的 `LCAO.Stationary r` 是“对所有对偶测试向量 `w` 有 `∑ μ w_μ r_μ=0`”，" ++
  "在实向量空间中由单项测试向量推出 `r=0`（`lcStationaryZero`）；其平方和 `residualSq r` 为零也当且仅当 " ++
  "`LCAO.Stationary r`（`residualSqZero`）；对 LCAO 久期残差 `r=residual H S E c`，这等价于 `LCAO.Secular`" ++
  "（`lcSecularStationary`）。右端 TH-000224 的 `gradSq M κ=∑ᵢ G(κ)_i²` 与 `residualSq (M.G κ)` 定义相同" ++
  "（`sgmSquaredGradient`），因此 `LCAO.Stationary (M.G κ)` 与 `SGM.IsSCF M κ` 也等价（`sgmStationaryZero`）。" ++
  "共享的只是“零向量 ↔ 平方和为零 ↔ 驻点性”的代数骨架；LCAO 的向量位于固定 `(H,S,E)` 的原子轨道系数空间，" ++
  "SGM 的向量位于轨道转动参数空间，两个参数空间既不相同也无已证相互映射。见证用 `n=1,H=6,S=2`：" ++
  "`E=3,c=1` 的残差为零（驻点），`E=2,c=1` 的残差非零；SGM 的 `minModel` 在原点 `gradSq=0` 且在 `κ=1` 时 " ++
  "`gradSq=1`。因此这不是 LCAO 与 SGM 的模型等价或结果等价，只是驻点判据的数学巧合。" ++
  " / A `mathematicalCoincidence` is proved: both endpoints formulate stationarity as vanishing of a finite real " ++
  "first-variation vector. The left TH-000054 `LCAO.Stationary r` means `∑ μ w_μ r_μ=0` for every dual test " ++
  "vector `w`; over real vectors, testing on one coordinate yields `r=0` (`lcStationaryZero`). The squared sum " ++
  "`residualSq r` vanishes iff `LCAO.Stationary r` (`residualSqZero`), and for the LCAO secular residual " ++
  "`r=residual H S E c` this is equivalent to `LCAO.Secular` (`lcSecularStationary`). The right TH-000224 " ++
  "`gradSq M κ=∑ᵢ G(κ)_i²` has the same defining sum of squares as `residualSq (M.G κ)` (`sgmSquaredGradient`), " ++
  "so `LCAO.Stationary (M.G κ)` is equivalent to `SGM.IsSCF M κ` (`sgmStationaryZero`). The shared content is only " ++
  "the algebraic skeleton 'zero vector ↔ zero sum of squares ↔ stationarity'; the LCAO vector lies in AO-coefficient " ++
  "space for fixed `(H,S,E)`, while the SGM vector lies in orbital-rotation parameter space, and the two parameter " ++
  "spaces are neither equal nor equipped with a proved mutual map. The witness uses `n=1,H=6,S=2`: `E=3,c=1` has " ++
  "zero residual (stationary) while `E=2,c=1` has nonzero residual; the SGM `minModel` has `gradSq=0` at the " ++
  "origin and `gradSq=1` at `κ=1`. Hence this is not model or result equivalence between LCAO and SGM, only a " ++
  "mathematical coincidence of stationarity criteria."

end ChemRelation
