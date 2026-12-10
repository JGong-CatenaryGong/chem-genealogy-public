/-
  ChemRelation — proofs for the variational/Weyl conditional composition.

  【中文】主证明链为
  `E₁(A) ≤ E₁(A+B) = M.energy 0 ≤ M.energyExpectation φ = R(A+B, encode φ)`，
  其中右端 `weyl_psd` 给出第一步，左端变分定理给出第二步。桥前提 B1--B3
  全部作为显式假设。具体见证取 `A = 0`、`B = 1` 的一维矩阵和左端
  `groundState`，给出数值链 `0 ≤ 1 ≤ 1`。

  [English] The main proof chain is
  `E₁(A) ≤ E₁(A+B) = M.energy 0 ≤ M.energyExpectation φ = R(A+B, encode φ)`;
  the right `weyl_psd` theorem gives the first inequality and the left
  variational theorem gives the second. Bridge premises B1--B3 remain explicit
  hypotheses. The concrete witness uses one-dimensional matrices `A = 0`,
  `B = 1` and the left `groundState`, yielding the numeric chain `0 ≤ 1 ≤ 1`.
-/
import Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace ChemRelation

open Matrix
open scoped ComplexConjugate InnerProductSpace

/-- 【中文】条件组合核心：在桥 B1--B3 与右端半正定假设下，左端变分下界
    与右端 Weyl 单调性组合为受微扰 Rayleigh 商的下界。
    [English] Core conditional composition: under bridges B1--B3 and the right
    positive-semidefinite hypothesis, the left variational lower bound and the
    right Weyl monotonicity combine into a lower bound for the perturbed
    Rayleigh quotient. -/
theorem variational_weyl_chain {State : Type*} (M : VAR.ExpansionModel State)
    (φ : State) (hφ : M.Admissible φ) {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) (hBpsd : ChemLean.WeylHerm.IsPosSemidef B)
    (encode : State → EuclideanSpace ℂ (Fin N))
    (hbridge : VariationalWeylBridge M A B hA hB φ encode) :
    ChemLean.WeylHerm.energy hA 1 ≤ rayleigh (A + B) (encode φ) := by
  have hleft := VAR.variational_upper_bound M φ hφ
  have hright := ChemLean.WeylHerm.weyl_psd hA hB hBpsd (k := 1) (by omega) hN
  have hground : M.energy 0 = ChemLean.WeylHerm.energy (hA.add hB) 1 := hbridge.2.1
  have hexpect : M.energyExpectation φ = rayleigh (A + B) (encode φ) := hbridge.2.2
  rw [hground, hexpect] at hleft
  exact hright.trans hleft

/-- 【中文】一维复 Euclidean 空间中的单位基向量。
    [English] The unit basis vector in one-dimensional complex Euclidean space. -/
noncomputable def unitVector : EuclideanSpace ℂ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℂ)

lemma unitVector_norm : ‖unitVector‖ = 1 := by
  simp [unitVector]

/-- 【中文】一维矩阵 `mat r` 在单位基向量上的 Rayleigh 商等于 `r`。
    [English] The Rayleigh quotient of the one-dimensional matrix `mat r` at
    the unit basis vector equals `r`. -/
lemma rayleigh_mat (r : ℝ) :
    rayleigh (ChemLean.WeylHerm.OneDim.mat r) unitVector = r := by
  unfold rayleigh
  rw [ChemLean.WeylHerm.OneDim.toEuclideanLin_mat, inner_smul_right]
  have hinner : ⟪unitVector, unitVector⟫_ℂ = 1 := by
    simp [unitVector]
  rw [hinner]
  simp

/-- 【中文】见证编码：把任意左端系数序列送到同一单位基向量；桥只对
    所选 `groundState` 要求期望相等。 [English] Witness encoding: every left
    coefficient sequence is sent to the same unit basis vector; the bridge
    requires expectation equality only for the selected `groundState`. -/
noncomputable def witnessEncode : (ℕ → ℂ) → EuclideanSpace ℂ (Fin 1) :=
  fun _ => unitVector

noncomputable def witnessA : Matrix (Fin 1) (Fin 1) ℂ :=
  ChemLean.WeylHerm.OneDim.mat 0

noncomputable def witnessB : Matrix (Fin 1) (Fin 1) ℂ :=
  ChemLean.WeylHerm.OneDim.mat 1

lemma witnessA_hermitian : witnessA.IsHermitian :=
  ChemLean.WeylHerm.OneDim.mat_hermitian 0

lemma witnessB_hermitian : witnessB.IsHermitian :=
  ChemLean.WeylHerm.OneDim.mat_hermitian 1

lemma witnessB_psd : ChemLean.WeylHerm.IsPosSemidef witnessB :=
  ChemLean.WeylHerm.OneDim.isPosSemidef_mat (by norm_num)

lemma witness_sum : witnessA + witnessB = ChemLean.WeylHerm.OneDim.mat 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [witnessA, witnessB, ChemLean.WeylHerm.OneDim.mat]

/-- 【中文】非空桥见证：左端 `ladderModel` 的 `groundState` 与一维矩阵
    `A=0`、`B=1` 满足全部三个桥前提。
    [English] Non-empty bridge witness: the left `ladderModel` with
    `groundState` and the one-dimensional matrices `A=0`, `B=1` satisfy all
    three bridge premises. -/
theorem witness_bridge :
    VariationalWeylBridge VAR.ladderModel witnessA witnessB
      witnessA_hermitian witnessB_hermitian VAR.groundState witnessEncode := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [NormalizedEncoding, witnessEncode] using unitVector_norm
  · change VAR.ladderModel.energy 0 =
      ChemLean.WeylHerm.energy (witnessA_hermitian.add witnessB_hermitian) 1
    rw [VAR.ladderModel_energy_zero]
    have hcongr := ChemLean.WeylHerm.OneDim.energy_congr
      (witnessA_hermitian.add witnessB_hermitian)
      (ChemLean.WeylHerm.OneDim.mat_hermitian 1) witness_sum 1
    exact (hcongr.trans (ChemLean.WeylHerm.OneDim.energy_mat 1)).symm
  · change VAR.ladderModel.energyExpectation VAR.groundState =
      rayleigh (witnessA + witnessB) unitVector
    rw [VAR.groundState_expectation, witness_sum, rayleigh_mat]

/-- 【中文】见证中的受微扰本征值计算。
    [English] Computation of the perturbed eigenvalue in the witness. -/
lemma witness_perturbed_energy :
    ChemLean.WeylHerm.energy (witnessA_hermitian.add witnessB_hermitian) 1 = 1 := by
  have hcongr := ChemLean.WeylHerm.OneDim.energy_congr
    (witnessA_hermitian.add witnessB_hermitian)
    (ChemLean.WeylHerm.OneDim.mat_hermitian 1) witness_sum 1
  exact hcongr.trans (ChemLean.WeylHerm.OneDim.energy_mat 1)

/-- 【中文】左端归一化前提不可删除：已接受的 `unnormalizedState` 反例。
    [English] The left normalization premise cannot be removed: the accepted
    `unnormalizedState` counterexample. -/
theorem LeftNormalizationLoadBearing :
    VAR.ladderModel.wellBehaved VAR.unnormalizedState ∧
      ¬ VAR.ladderModel.normalized VAR.unnormalizedState ∧
      VAR.ladderModel.energyExpectation VAR.unnormalizedState <
        VAR.ladderModel.energy 0 :=
  VAR.witness_normalization_load_bearing

/-- 【中文】右端半正定前提不可删除：负扰动使基态能量下降。
    [English] The right positive-semidefinite premise cannot be removed: a
    negative perturbation lowers the ground energy. -/
theorem RightPSDLoadBearing :
    ¬ ChemLean.WeylHerm.IsPosSemidef (ChemLean.WeylHerm.OneDim.mat (-1 : ℝ)) ∧
      ChemLean.WeylHerm.energy
        ((ChemLean.WeylHerm.OneDim.mat_hermitian (0 : ℝ)).add
          (ChemLean.WeylHerm.OneDim.mat_hermitian (-1 : ℝ))) 1 <
        ChemLean.WeylHerm.energy (ChemLean.WeylHerm.OneDim.mat_hermitian (0 : ℝ)) 1 :=
  ChemLean.WeylHerm.OneDim.nsd_counterexample

end ChemRelation
