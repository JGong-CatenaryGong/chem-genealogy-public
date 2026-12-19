/-
  Main declaration for the relation between TH-000224 (SGM) and TH-000229
  (NO).

  The candidate space fixes a left-hand finite-dimensional smooth
  orbital-rotation model `M : SGM.RotationModel K` at a point `κ : SGM.Rot K`
  and a right-hand finite-dimensional real Schmidt principal expansion
  `c : Fin n → ℝ`.  The proved relation is a **mathematical coincidence**
  (`mathematicalCoincidence`): both accepted artifacts use the squared
  Frobenius / Hilbert–Schmidt norm, and the left squared-gradient objective
  is exactly the right squared Hilbert–Schmidt norm of the diagonal operator
  built from the gradient vector.

  The main declaration `ChemRelation.Result` proves:

  1. BP1: `SGM.gradSq M κ = NO.hsSq (NO.diagOp (M.G κ))` for every left model
     and point;
  2. BP2: `SGM.IsSCF M κ ↔ NO.diagOp (M.G κ) = 0`;
  3. the two accepted zero-set theorems are both instances on the same object:
     `SGM.gradSq M κ = 0 ↔ SGM.IsSCF M κ` and
     `NO.hsSq (NO.diagOp (M.G κ)) = 0 ↔ NO.diagOp (M.G κ) = 0`;
  4. BP3: `NO.hsSq (NO.diagOp c) = SGM.quadE (fun _ => 2) c`;
  5. the right truncated state's squared norm is the left quadratic model's
     squared-gradient objective at the truncation selector:
     `NO.hsSq (NO.truncOp k c) = SGM.gradSq (SGM.quadModel c) (truncSelector K k)`;
  6. left local/global energy minima have zero right squared Hilbert–Schmidt
     norm under the bridge.

  No physical identification between orbital rotations and wavefunction
  coefficients, and no identification between SCF stationarity and rank-k
  truncation optimality, is claimed.  Those candidate bridges are recorded as
  excluded/open in the report.

  本文件给出 TH-000224（SGM）与 TH-000229（NO）关系的主声明。候选空间固定
  左侧有限维光滑轨道转动模型与点，以及右侧有限维实 Schmidt 主展开。证明的
  关系是**数学巧合**：双方都使用平方 Frobenius / Hilbert–Schmidt 范数，左侧
  平方梯度目标恰是由梯度向量构造的对角算子的右侧平方 Hilbert–Schmidt 范数。
  主声明证明 (1) BP1 恒等式；(2) BP2 零点集对应；(3) 双方已接受零点集定理
  在同一对象上的两个实例；(4) BP3 共享二次能量；(5) 左侧局域/全局能量极小
  点在桥下具有右侧零平方 Hilbert–Schmidt 范数。不断言轨道转动与波函数系数
  之间的物理识别，也不断言 SCF 驻点性与 rank-k 截断最优性的识别；这些候选桥
  在报告中记为 excluded/open。
-/
import Proofs

noncomputable section

open Classical

namespace ChemRelation

/-- **Primary theorem.**  The proved relation between TH-000224 and TH-000229 is
    the mathematical coincidence of their squared Frobenius / Hilbert–Schmidt
    norm identities, with the explicit zero-set and quadratic-energy
    correspondences derived from it.

    主定理：TH-000224 与 TH-000229 之间被证明的关系是双方平方 Frobenius /
    Hilbert–Schmidt 范数恒等式的数学巧合，以及由此导出的显式零点集与二次能量
    对应。 -/
theorem Result :
    (∀ (K : ℕ) (M : SGM.RotationModel K) (κ : SGM.Rot K),
        SGM.gradSq M κ = NO.hsSq (NO.diagOp (M.G κ))) ∧
    (∀ (K : ℕ) (M : SGM.RotationModel K) (κ : SGM.Rot K),
        SGM.IsSCF M κ ↔ NO.diagOp (M.G κ) = 0) ∧
    (∀ (K : ℕ) (M : SGM.RotationModel K) (κ : SGM.Rot K),
        (SGM.gradSq M κ = 0 ↔ SGM.IsSCF M κ) ∧
        (NO.hsSq (NO.diagOp (M.G κ)) = 0 ↔ NO.diagOp (M.G κ) = 0)) ∧
    (∀ (K : ℕ) (c : SGM.Rot K),
        NO.hsSq (NO.diagOp c) = SGM.quadE (fun _ : Fin K => (2 : ℝ)) c) ∧
    (∀ (K : ℕ) (c : SGM.Rot K) (k : ℕ),
        NO.hsSq (NO.truncOp k c) =
          SGM.gradSq (SGM.quadModel c) (truncSelector K k)) ∧
    (∀ (K : ℕ) (M : SGM.RotationModel K) (κ : SGM.Rot K),
        (IsLocalMin M.E κ → NO.hsSq (NO.diagOp (M.G κ)) = 0) ∧
        (SGM.IsGlobalMin M κ → NO.hsSq (NO.diagOp (M.G κ)) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K M κ
    exact gradSq_eq_hsSq_diag M κ
  · intro K M κ
    exact isSCF_iff_diagOp_zero M κ
  · intro K M κ
    exact ⟨SGM.gradSq_eq_zero_iff M κ, NO.hsSq_eq_zero _⟩
  · intro K c
    exact hsSq_diag_eq_quadE c
  · intro K c k
    exact hsSq_truncOp_eq_gradSq_truncSelector c k
  · intro K M κ
    exact ⟨localMin_hsSq_zero M κ, globalMin_hsSq_zero M κ⟩

namespace Witness

/-- Concrete left-hand point: `κ = (1, 1)` in `SGM.Rot 2`. -/
def witnessKappa : SGM.Rot 2 := fun _ => 1

/-- The nonempty concrete witness: on the left saddle model at `κ = (1, 1)`
    the gradient is `(1, -1)`, so `J = 2`; on the right the corresponding
    diagonal operator has squared Hilbert–Schmidt norm `2`.  The point is not
    SCF and the diagonal operator is nonzero, so the witness is not a vacuous
    zero instance.

    非空具体见证：左侧鞍点模型在 `κ = (1, 1)` 处的梯度为 `(1, -1)`，故
    `J = 2`；右侧对应对角算子的平方 Hilbert–Schmidt 范数为 `2`。该点不是
    SCF，对角算子非零，因此不是空洞的零点见证。 -/
def witnessStatement : Prop :=
  SGM.gradSq SGM.saddleModel witnessKappa = 2 ∧
  NO.hsSq (NO.diagOp (SGM.saddleModel.G witnessKappa)) = 2 ∧
  SGM.gradSq SGM.saddleModel witnessKappa =
    NO.hsSq (NO.diagOp (SGM.saddleModel.G witnessKappa)) ∧
  ¬ SGM.IsSCF SGM.saddleModel witnessKappa ∧
  NO.diagOp (SGM.saddleModel.G witnessKappa) ≠ 0

lemma witness_gradSq :
    SGM.gradSq SGM.saddleModel witnessKappa = 2 := by
  simp [SGM.gradSq, SGM.saddleModel, SGM.quadModel, SGM.quadG, witnessKappa]

lemma witness_hsSq :
    NO.hsSq (NO.diagOp (SGM.saddleModel.G witnessKappa)) = 2 := by
  rw [← gradSq_eq_hsSq_diag SGM.saddleModel witnessKappa]
  exact witness_gradSq

lemma witness_not_scf : ¬ SGM.IsSCF SGM.saddleModel witnessKappa := by
  intro h
  have h0 := congrFun h 0
  simp [SGM.saddleModel, SGM.quadModel, SGM.quadG, witnessKappa] at h0

lemma witness_diagOp_ne_zero :
    NO.diagOp (SGM.saddleModel.G witnessKappa) ≠ 0 := by
  intro h
  apply witness_not_scf
  rw [isSCF_iff_diagOp_zero SGM.saddleModel witnessKappa]
  exact h

/-- A second nonempty concrete witness using the accepted right-hand witness
    `NO.witnessC = (4/5, 3/5)` and `k = 1`: the left quadratic model's
    squared-gradient objective at the truncation selector is `16/25`, which is
    exactly `NO.truncNormSq 1 NO.witnessC` and the squared norm of the
    unnormalised truncation `NO.truncOp 1 NO.witnessC`.

    第二个非空具体见证：使用右侧已接受见证 `NO.witnessC = (4/5, 3/5)` 与
    `k = 1`。左侧二次模型在截断选择向量处的平方梯度目标为 `16/25`，恰等于
    `NO.truncNormSq 1 NO.witnessC` 与未归一化截断
    `NO.truncOp 1 NO.witnessC` 的平方范数。 -/
theorem witness_truncation :
    SGM.gradSq (SGM.quadModel NO.witnessC) (truncSelector 2 1) = 16 / 25 ∧
    NO.hsSq (NO.truncOp 1 NO.witnessC) = 16 / 25 := by
  have hprefix : NO.truncNormSq 1 NO.witnessC = 16 / 25 := by
    unfold NO.truncNormSq NO.witnessC
    simp
    norm_num
  have hgrad : SGM.gradSq (SGM.quadModel NO.witnessC) (truncSelector 2 1) =
      NO.truncNormSq 1 NO.witnessC :=
    gradSq_quadModel_truncSelector NO.witnessC 1
  have hSq : NO.hsSq (NO.truncOp 1 NO.witnessC) =
      SGM.gradSq (SGM.quadModel NO.witnessC) (truncSelector 2 1) :=
    hsSq_truncOp_eq_gradSq_truncSelector NO.witnessC 1
  exact ⟨by rw [hgrad, hprefix], by rw [hSq, hgrad, hprefix]⟩

/-- The main nonempty concrete witness. -/
theorem witness_Result : witnessStatement := by
  refine ⟨witness_gradSq, witness_hsSq, ?_, witness_not_scf,
    witness_diagOp_ne_zero⟩
  exact gradSq_eq_hsSq_diag SGM.saddleModel witnessKappa

end Witness

end ChemRelation
