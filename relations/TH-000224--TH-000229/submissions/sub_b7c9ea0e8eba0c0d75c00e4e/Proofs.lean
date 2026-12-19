/-
  Proofs for the mathematical-coincidence relation between TH-000224 (SGM)
  and TH-000229 (NO), using the explicit bridges of `Definitions.lean`.

  The central identity is purely a squared-norm identity: the left
  squared-gradient objective `∑ᵢ (G κ i)²` and the right squared
  Hilbert–Schmidt norm of a diagonal coefficient operator `∑ᵢ cᵢ²` are the
  same finite sum of squares.  The right-hand accepted theorem
  `NO.hsSq_diag` identifies the operator norm with the coefficient sum, and
  the left-hand accepted definitions identify `SGM.gradSq` with the gradient
  sum.  No Hessian, saddle, rank or natural-orbital result is transferred;
  only the squared norm of the right truncation operator is matched at the
  truncation selector (BP7).

  本文件给出 TH-000224（SGM）与 TH-000229（NO）数学巧合关系的证明。中心恒等式
  只是平方范数恒等式：左侧平方梯度目标 `∑ᵢ (G κ i)²` 与右侧对角系数算子的
  平方 Hilbert–Schmidt 范数 `∑ᵢ cᵢ²` 是同一个有限平方和。右侧已接受定理
  `NO.hsSq_diag` 把算子范数化为系数平方和，左侧已接受定义把 `SGM.gradSq`
  化为梯度平方和。这里不转移 Hessian、鞍点、秩或自然轨道结果；只在截断选择
向量处匹配右侧截断算子的平方范数（BP7）。
-/
import Definitions

noncomputable section

open Classical

namespace ChemRelation

/-- **BP1 proof.**  The left squared-gradient objective equals the right
    squared Hilbert–Schmidt norm of the diagonal coefficient operator with the
    same coordinate vector.

    BP1 证明：左侧平方梯度目标等于坐标向量相同的对角系数算子的右侧平方
    Hilbert–Schmidt 范数。 -/
lemma gradSq_eq_hsSq_diag {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K) :
    SGM.gradSq M κ = NO.hsSq (NO.diagOp (M.G κ)) := by
  rw [NO.hsSq_diag]
  rfl

/-- **BP2 proof.**  The left SCF condition (vanishing gradient) is equivalent
    to the vanishing of the corresponding diagonal coefficient operator on the
    right.  This uses both accepted zero-set theorems:
    `SGM.gradSq_eq_zero_iff` and `NO.hsSq_eq_zero`.

    BP2 证明：左侧 SCF 条件（梯度为零）等价于右侧对应对角系数算子为零。
    证明使用双方已接受的零点集定理 `SGM.gradSq_eq_zero_iff` 与
    `NO.hsSq_eq_zero`。 -/
lemma isSCF_iff_diagOp_zero {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K) :
    SGM.IsSCF M κ ↔ NO.diagOp (M.G κ) = 0 := by
  rw [← SGM.gradSq_eq_zero_iff M κ]
  rw [gradSq_eq_hsSq_diag]
  exact NO.hsSq_eq_zero _

/-- **BP3 proof.**  The right squared Hilbert–Schmidt norm of a diagonal
    coefficient operator is exactly a left quadratic energy with coefficient
    vector constantly `2`.

    BP3 证明：对角系数算子的右侧平方 Hilbert–Schmidt 范数恰好是系数向量恒为
    `2` 的左侧二次能量。 -/
lemma hsSq_diag_eq_quadE {K : ℕ} (c : SGM.Rot K) :
    NO.hsSq (NO.diagOp c) = SGM.quadE (fun _ : Fin K => (2 : ℝ)) c := by
  rw [NO.hsSq_diag]
  unfold SGM.quadE
  refine Finset.sum_congr rfl (fun i _ => ?_)
  norm_num

/-- The right squared norm of the diagonal operator built from a left gradient
    is nonnegative, as an instance of `NO.hsSq_nonneg`.

    左侧梯度构造的对角算子的右侧平方范数非负，这是 `NO.hsSq_nonneg` 的
    一个实例。 -/
lemma hsSq_diag_grad_nonneg {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K) :
    0 ≤ NO.hsSq (NO.diagOp (M.G κ)) :=
  NO.hsSq_nonneg _

/-- Left local energy minima map to zero right squared Hilbert–Schmidt norm
    under the bridge.

    在桥下，左侧局域能量极小点映到右侧平方 Hilbert–Schmidt 范数为零。 -/
lemma localMin_hsSq_zero {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K)
    (hmin : IsLocalMin M.E κ) :
    NO.hsSq (NO.diagOp (M.G κ)) = 0 := by
  rw [← gradSq_eq_hsSq_diag]
  exact SGM.localMin_gradSq_zero M κ hmin

/-- Left global energy minima map to zero right squared Hilbert–Schmidt norm
    under the bridge.

    在桥下，左侧全局能量极小点映到右侧平方 Hilbert–Schmidt 范数为零。 -/
lemma globalMin_hsSq_zero {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K)
    (hmin : SGM.IsGlobalMin M κ) :
    NO.hsSq (NO.diagOp (M.G κ)) = 0 := by
  rw [← gradSq_eq_hsSq_diag]
  exact SGM.globalMin_gradSq_zero M κ hmin

end ChemRelation

namespace ChemRelation

/-- The left quadratic model's squared-gradient objective at the truncation
    selector equals the right truncation prefix weight `NO.truncNormSq`.

    左侧二次模型在截断选择向量处的平方梯度目标等于右侧截断前缀权重
    `NO.truncNormSq`。 -/
lemma gradSq_quadModel_truncSelector {K : ℕ} (c : SGM.Rot K) (k : ℕ) :
    SGM.gradSq (SGM.quadModel c) (truncSelector K k) = NO.truncNormSq k c := by
  unfold SGM.gradSq SGM.quadModel SGM.quadG NO.truncNormSq truncSelector
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : (i : ℕ) < k <;> simp [h]

/-- The right truncated state's squared norm (the accepted theorem
    `NO.trunc_norm`) is the left quadratic model's squared-gradient objective
    at the truncation selector.

    右侧截断态的平方范数（已接受定理 `NO.trunc_norm`）等于左侧二次模型在
    截断选择向量处的平方梯度目标。 -/
lemma hsSq_truncOp_eq_gradSq_truncSelector {K : ℕ} (c : SGM.Rot K) (k : ℕ) :
    NO.hsSq (NO.truncOp k c) =
      SGM.gradSq (SGM.quadModel c) (truncSelector K k) := by
  rw [NO.trunc_norm]
  exact (gradSq_quadModel_truncSelector c k).symm

end ChemRelation
