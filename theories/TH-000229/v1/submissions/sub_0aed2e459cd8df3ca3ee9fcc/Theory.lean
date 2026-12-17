import Proofs

/-!
# NO — theory document

Natural orbitals and optimal rank-`k` truncation in the finite-dimensional real
Schmidt model of a two-electron wavefunction.
-/

namespace NO

/-- Bundle of the composite theorem and the concrete witness. -/
structure Bundle where
  result : ResultStatement
  witness : witnessStatement

/-- Every field is supplied by a checked theorem in `Proofs.lean`. -/
def bundle : Bundle :=
  { result := Result
    witness := witness }

/-- Bilingual theory summary. -/
def theory_summary : String :=
  "在有限维实 Schmidt 模型中，双电子波函数的主展开写为算子 `C bᵢ = cᵢ bᵢ`，" ++
  "单粒子约化密度矩阵 `γ = 2 C C*` 在自然轨道基下对角化，占据数 `nᵢ = 2 cᵢ² ≥ 0` 且总和为 `2`（归一化时）。" ++
  "对按权重非增排序的展开，保留前 `k` 个轨道的截断误差平方等于被丢弃尾部权重；在全部秩不超过 `k` 的算子中，" ++
  "未归一化截断使 Hilbert–Schmidt 误差最小。归一化后，任何单位范数秩不超过 `k` 的近似 `X` 满足 " ++
  "`‖C − X‖² ≥ 2 − 2√(∑ᵢ<k cᵢ²)`，等号由归一化截断 `N_k⁻¹ ∑ᵢ<k cᵢ φᵢ⊗φᵢ` 取得；当 `k` 达到主展开的 Schmidt 秩时截断恢复精确态。" ++
  "一般复杂波函数的连续 `L²` 积分、复相位约定与任意波函数的 Schmidt 分解存在性未在本质子模型中构造，已在 `premise_gaps` 标明。" ++
  " / In the finite-dimensional real Schmidt model, the principal expansion of a two-electron state is " ++
  "the operator `C bᵢ = cᵢ bᵢ`. Its one-particle reduced density operator `γ = 2 C C*` is diagonal in the natural-orbital basis, " ++
  "with occupation numbers `nᵢ = 2 cᵢ² ≥ 0` summing to `2` after normalization. For weights ordered nonincreasingly, " ++
  "the squared truncation error of keeping the first `k` orbitals equals the discarded tail weight, and among all operators of rank at most `k`, " ++
  "the unnormalised truncation minimizes the Hilbert–Schmidt error. After renormalization, every unit-norm rank-at-most-`k` approximation `X` satisfies " ++
  "`‖C − X‖² ≥ 2 − 2√(∑ᵢ<k cᵢ²)`, with equality attained by `N_k⁻¹ ∑ᵢ<k cᵢ φᵢ⊗φᵢ`; when `k` reaches the Schmidt rank of the principal expansion, truncation recovers the exact state. " ++
  "The continuous `L²` integral for general complex wavefunctions, complex phase conventions, and the existence of a Schmidt decomposition for an arbitrary wavefunction are not constructed in the substantive submodel and are recorded in `premise_gaps`."

end NO
