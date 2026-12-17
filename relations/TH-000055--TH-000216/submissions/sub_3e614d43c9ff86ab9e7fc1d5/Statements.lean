/-
  ChemRelation — Statements.lean

  【中文】公开陈述层：
  * 主声明 `ChemRelation.Result`：在 HMO 的成键符号约定 `β < 0` 下，桥接算符
    `hückelOp P` 的 Rayleigh 商下确界等于 HMO 三碳链基态轨道能量 `Eplus P`；
    SCI 的有限维基态本征值定理与选择子空间变分上界定理均可在该算符上实例化；
    且 HMO 的成键本征向量 `ψ₊`（提升到 `HückelSpace`）就是达到下确界的本征向量。
  * 相容性边界/排除点引理 `naiveBlockEmbedding_impossible`：三碳链 Hückel 矩阵的
    所有对角元都等于 `α`，因此把它按 1+2 对角块直接读成 `EpsteinNesbetModel Unit (Fin 2)`
    的参考能量/外部对角元会令 Epstein–Nesbet 分母为零，违反 SCI 的 `denom_ne` 前提；
    所以不能把 HMO 矩阵当作 SCI 的 `FullCIModel` 行列式块模型。
  * 非空具体见证 `witness`：参数 `α = 0, β = -1`（`HMO.Examples.params`）满足 `β < 0`，
    给出 `Eplus = -√2 < 0 = Ezero`，`ψ₊` 的 Rayleigh 商为 `-√2`、`ψ₀` 的 Rayleigh 商为
    `0 > -√2`，且这两个向量均非零。

  【English】Public statement layer:
  * Main declaration `ChemRelation.Result`: under the HMO bonding sign convention
    `β < 0`, the Rayleigh-quotient infimum of the bridged operator `hückelOp P` equals
    the HMO three-carbon-chain ground orbital energy `Eplus P`; the SCI finite-dimensional
    ground-state eigenvalue theorem and the SCI selected-subspace variational upper-bound
    theorem both instantiate at this operator; and the HMO bonding eigenvector `ψ₊`
    (lifted to `HückelSpace`) attains the infimum.
  * Compatibility-boundary / exclusion lemma `naiveBlockEmbedding_impossible`: every
    diagonal entry of the three-carbon-chain Hückel matrix equals `α`, so reading it
    naively as the 1+2 diagonal blocks of an `EpsteinNesbetModel Unit (Fin 2)`
    (reference energy / external diagonal) makes the Epstein–Nesbet denominators zero,
    violating SCI's `denom_ne` hypothesis; hence the HMO matrix cannot serve as an SCI
    `FullCIModel` determinant-block model.
  * Nonempty concrete witness `witness`: with `α = 0, β = -1` (`HMO.Examples.params`)
    we have `β < 0`, `Eplus = -√2 < 0 = Ezero`, the Rayleigh quotient of `ψ₊` is `-√2`,
    that of `ψ₀` is `0 > -√2`, and both vectors are nonzero.
-/
import Proofs

namespace ChemRelation

open scoped BigOperators
open HMO SCI

/-- The main declaration of the relation package.

For every Hückel parameter pair `P` with `β < 0`:
1. the bridge premise `bridgePremise P` holds (discharged bridge B1);
2. the Rayleigh-quotient infimum of the symmetric operator `hückelOp P` on
   `EuclideanSpace ℝ (Fin 3)` equals the HMO ground orbital energy `Eplus P`;
3. `Eplus P` is an eigenvalue of `hückelOp P` by SCI's
   `variational_ground_is_eigenvalue`;
4. for every nontrivial subspace `S`, the SCI subspace variational energy is `≥ Eplus P`
   by SCI's `variational_selected_subspace_ge_ground`;
5. the HMO eigenvector `ψ₊` attains the infimum and is an eigenvector of `hückelOp P`
   with eigenvalue `Eplus P`. -/
theorem Result (P : HMO.HückelParameters) (hβ : P.beta < 0) :
    bridgePremise P ∧
    (⨅ x : {x : HückelSpace // x ≠ 0},
        (hückelOp P).rayleighQuotient (x : HückelSpace)) = HMO.Eplus P ∧
    Module.End.HasEigenvalue (hückelOp P).toLinearMap (HMO.Eplus P) ∧
    (∀ (S : Submodule ℝ HückelSpace) [Nontrivial S],
      HMO.Eplus P ≤ ⨅ x : {x : S // x ≠ 0},
        (hückelOp P).rayleighQuotient ((x : S) : HückelSpace)) ∧
    (hückelOp P).rayleighQuotient psiPlusVec = HMO.Eplus P ∧
    hückelOp P psiPlusVec = HMO.Eplus P • psiPlusVec :=
  result_holds P hβ

/-- Compatibility boundary / exclusion point: no SCI `EpsteinNesbetModel Unit (Fin 2)`
can take its reference energy and an external diagonal from the diagonals of the
three-carbon-chain Hückel matrix, because all Hückel diagonal entries equal `α` and
hence the Epstein–Nesbet denominator vanishes, contradicting `denom_ne`. -/
theorem naiveBlockEmbedding_impossible
    (M : SCI.EpsteinNesbetModel Unit (Fin 2)) (P : HMO.HückelParameters)
    (href : M.refEnergy () = HMO.chain3 P 0 0)
    (hdiag : M.diag 0 = HMO.chain3 P 1 1) : False := by
  have h0 : M.refEnergy () = P.alpha := by
    rw [href]
    exact HMO.card_coulomb_integral P 0
  have h1 : M.diag 0 = P.alpha := by
    rw [hdiag]
    exact HMO.card_coulomb_integral P 1
  have hne := M.denom_ne 0 ()
  rw [h0, h1, sub_self] at hne
  exact hne rfl

/-- Nonempty concrete witness for the main result, at `α = 0, β = -1`
(`HMO.Examples.params`). -/
theorem witness :
    HMO.Examples.params.beta < 0 ∧
    HMO.Eplus HMO.Examples.params = -Real.sqrt 2 ∧
    HMO.Ezero HMO.Examples.params = 0 ∧
    HMO.Eplus HMO.Examples.params < HMO.Ezero HMO.Examples.params ∧
    (hückelOp HMO.Examples.params).rayleighQuotient psiPlusVec = -Real.sqrt 2 ∧
    (hückelOp HMO.Examples.params).rayleighQuotient psiZeroVec = 0 ∧
    psiPlusVec ≠ 0 ∧ psiZeroVec ≠ 0 := by
  refine ⟨HMO.Examples.params_beta_neg, ?_, ?_, ?_, ?_, ?_,
    psiPlusVec_ne_zero, psiZeroVec_ne_zero⟩
  · simp only [HMO.Eplus, HMO.Examples.params]
    ring
  · simp [HMO.Ezero, HMO.Examples.params]
  · simp only [HMO.Eplus, HMO.Ezero, HMO.Examples.params]
    nlinarith [sqrt2_pos]
  · rw [rayleigh_psiPlus]
    simp only [HMO.Eplus, HMO.Examples.params]
    ring
  · rw [rayleigh_psiZero]
    simp [HMO.Ezero, HMO.Examples.params]

end ChemRelation