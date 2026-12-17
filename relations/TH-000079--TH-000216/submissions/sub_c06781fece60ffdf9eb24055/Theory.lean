import Proofs

/-!
# ChemRelation — theory document

Relation between accepted theory TH-000079 (Hückel chain and ring spectra) and
TH-000216 (selected-CI second-order determinant selection criterion).

The relation proved here is a `conditionalComposition`: the explicit open-chain
Hückel eigenpairs of the left endpoint supply normalized trial vectors for the
abstract Rayleigh–Ritz inequality of the right endpoint. The transport to the
real Euclidean space `EuclideanSpace ℝ (Fin N)` is a convention-level bridge;
no identity between a one-electron Hückel model and a many-electron CI model is
claimed.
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

/-- Bilingual summary of the proved relation and its boundary. -/
def theory_summary : String :=
  "在有限维实内积空间框架内证明 `conditionalComposition`：左端 TH-000079 的开链 Hückel 算子 " ++
  "`chainOperator α β N` 经 `WithLp.toLp 2` 搬到 `EuclideanSpace ℝ (Fin N)` 后保留其本征对 " ++
  "`chainCoeff j` 与本征值 `chainEnergy α β j`，且归一化平方范数为 1；右端 TH-000216 的" ++
  "`variational_selected_subspace_ge_ground` 对任意实内积空间中的连续线性算子和非平凡子空间给出 " ++
  "Rayleigh 商下确界的变分不等式。将右端定理用于该 Hückel 算子及单个本征模张成的一维子空间，" ++
  "得到全空间变分下确界不超过任意 Hückel 轨道能量 `chainEnergy α β j`，进而也不超过链谱下确界；" ++
  "两端接口均直接引用。二站点 `α=0, β=1` 见证给出两种模的 Rayleigh 值 `1` 与 `-1`，且全空间下确界 " ++
  "不超过 `-1 < 1`。该关系只在共享的有限维实对称/变分结构内成立，不主张 Hückel 单电子模型与所选 CI " ++
  "多电子模型是同一物理对象；一般多电子行列式空间、连续谱和不均匀耦合不在桥内。" ++
  " / A `conditionalComposition` is proved in the finite-dimensional real inner-product-space framework: " ++
  "the open-chain Hückel operator `chainOperator α β N` of TH-000079 is transported to " ++
  "`EuclideanSpace ℝ (Fin N)` via `WithLp.toLp 2`, preserving its eigenpairs `chainCoeff j` and eigenvalues " ++
  "`chainEnergy α β j` with unit squared norm; the selected-CI theorem " ++
  "`variational_selected_subspace_ge_ground` of TH-000216 gives a Rayleigh-quotient variational inequality " ++
  "for any continuous linear operator and nontrivial subspace of a real inner product space. Applying it to the " ++
  "transported Hückel operator and the one-dimensional span of one eigenmode shows that the full-space " ++
  "variational infimum is at most every Hückel orbital energy `chainEnergy α β j`, and hence at most the " ++
  "infimum of the chain spectrum; both endpoint interfaces are referenced directly. The two-site witness at " ++
  "`α=0, β=1` has Rayleigh values `1` and `-1` and full-space infimum at most `-1 < 1`. The relation holds " ++
  "only within the shared finite-dimensional real spectral/variational structure and does not claim that a " ++
  "one-electron Hückel model and a many-electron selected-CI model are the same physical object; general " ++
  "many-electron determinant spaces, continuous spectra, and nonuniform couplings lie outside the bridge."

end ChemRelation
