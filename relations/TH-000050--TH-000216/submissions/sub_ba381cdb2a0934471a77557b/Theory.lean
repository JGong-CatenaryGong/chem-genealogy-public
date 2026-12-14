import Proofs

/-!
# ChemRelation — theory document
-/

namespace ChemRelation

/-- The relation result together with its concrete witness. -/
def bundle : Prop := ResultStatement ∧ witnessStatement

theorem bundle_proof : bundle := ⟨Result, witness⟩

def theory_summary : String :=
  "关系结论（conditionalComposition）：把选择性 CI 的满 CI 行列式基（`Ref ⊕ Ext`，" ++
  "用 `detEquiv` 以 `Fin K` 枚举）当作线性变分法的试探基 `F = 1` 时，重叠矩阵为单位阵 " ++
  "`S = 1`、系数即态向量；由 `externalCoupling_symm` 与对角块拼成的满 CI 矩阵 `fullCIMatrix` " ++
  "是对称的（`symmetryStatement`），其系数空间二次型 `c ⬝ᵥ (A *ᵥ c)` 恰等于右端的 `quadForm` " ++
  "（`quadFormStatement`），且 `toState` 下 `dot` 等于 `c ⬝ᵥ c`（`dotStatement`）。" ++
  "于是左端的 `SpectralResolution.ground_le_variationalEnergy`（取 `F = 1`）与谱分解给出的" ++
  "取等本征态合起来，推出右端的 `SCI.IsGroundEnergy (quadForm M) (dot) (R.energy R.lowest)`" ++
  "（`compositionStatement`）。这一组合只涉及变分上界部分；右端的选择准则与二阶估计 " ++
  "`ePT2` 不进入该结论。 / Relation (conditionalComposition): taking the full-CI determinant " ++
  "basis (`Ref ⊕ Ext`, enumerated by `detEquiv` on `Fin K`) as the linear-variation trial basis " ++
  "`F = 1`, the overlap matrix is the identity and coefficients coincide with state vectors; the " ++
  "full-CI matrix `fullCIMatrix` assembled from `externalCoupling_symm` and the diagonal blocks is " ++
  "symmetric, its coefficient-space quadratic form `c ⬝ᵥ (A *ᵥ c)` equals the right endpoint's " ++
  "`quadForm`, and under `toState` the right endpoint's `dot` equals `c ⬝ᵥ c`. Hence the left " ++
  "endpoint's `SpectralResolution.ground_le_variationalEnergy` (at `F = 1`) combined with the " ++
  "attaining eigenvector from the spectral resolution yields the right endpoint's " ++
  "`SCI.IsGroundEnergy (quadForm M) (dot) (R.energy R.lowest)`. The composition covers only the " ++
  "variational bound; the right endpoint's selection rule and second-order estimate `ePT2` do " ++
  "not enter this conclusion."

end ChemRelation
