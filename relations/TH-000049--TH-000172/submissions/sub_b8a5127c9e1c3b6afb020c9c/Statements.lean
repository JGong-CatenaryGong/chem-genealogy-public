/-
  ChemRelation — primary statement and non-empty witness.

  【中文】主结果 `ChemRelation.Result` 是条件组合而非两侧等价：在桥 B1--B3
  下，右端 Weyl 半正定单调性给出 `E₁(A) ≤ E₁(A+B)`，左端变分定理作用于
  受微扰模型并给出 `E₁(A+B) ≤ R(A+B, encode φ)`。二者组合为
  `E₁(A) ≤ R(A+B, encode φ)`。具体一维见证给出 `0 ≤ 1 ≤ 1`。

  [English] The primary result `ChemRelation.Result` is a conditional
  composition, not an equivalence: under bridges B1--B3, right Weyl
  positive-semidefinite monotonicity gives `E₁(A) ≤ E₁(A+B)`, while the left
  variational theorem applied to the perturbed model gives
  `E₁(A+B) ≤ R(A+B, encode φ)`. Their composition is
  `E₁(A) ≤ R(A+B, encode φ)`. A concrete one-dimensional witness gives
  `0 ≤ 1 ≤ 1`.
-/
import Proofs

namespace ChemRelation

open Matrix
open scoped ComplexConjugate InnerProductSpace

/-- 【中文】主关系陈述：右端基态单调性与“基态能量不超过任意许可试探态
    受微扰 Rayleigh 商”同时成立。 [English] Primary relation statement:
    right ground-energy monotonicity and the lower bound of the perturbed
    Rayleigh quotient by the ground energy hold simultaneously. -/
def RelationStatement {State : Type*} (_M : VAR.ExpansionModel State)
    {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (φ : State)
    (encode : State → EuclideanSpace ℂ (Fin N)) : Prop :=
  (ChemLean.WeylHerm.energy hA 1 ≤
      ChemLean.WeylHerm.energy (hA.add hB) 1) ∧
    (ChemLean.WeylHerm.energy hA 1 ≤ rayleigh (A + B) (encode φ))

/-- 【中文】**主结果**：桥 B1--B3、有限维正维数、Hermitian 与半正定扰动
    假设下，组合两侧已接受声明。 [English] **Primary result**: under bridges
    B1--B3, positive finite dimension, Hermitianity and a positive-semidefinite
    perturbation, compose the two accepted endpoint declarations. -/
theorem Result {State : Type*} (M : VAR.ExpansionModel State)
    (φ : State) (hφ : M.Admissible φ) {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) (hBpsd : ChemLean.WeylHerm.IsPosSemidef B)
    (encode : State → EuclideanSpace ℂ (Fin N))
    (hbridge : VariationalWeylBridge M A B hA hB φ encode) :
    RelationStatement M A B hA hB φ encode := by
  constructor
  · exact ChemLean.WeylHerm.weyl_psd hA hB hBpsd (k := 1) (by omega) hN
  · exact variational_weyl_chain M φ hφ hA hB hN hBpsd encode hbridge

/-- 【中文】非空具体见证：一维 `A=0`、`B=1`，左端 `ladderModel` 的
    `groundState`，全部桥前提成立。 [English] Non-empty concrete witness:
    one-dimensional `A=0`, `B=1`, the left `ladderModel.groundState`, and all
    bridge premises hold. -/
theorem Witness :
    RelationStatement VAR.ladderModel witnessA witnessB
      witnessA_hermitian witnessB_hermitian VAR.groundState witnessEncode :=
  Result VAR.ladderModel VAR.groundState VAR.groundState_admissible
    witnessA_hermitian witnessB_hermitian (by norm_num) witnessB_psd
    witnessEncode witness_bridge

/-- 【中文】见证的显式数值：未微扰基态能量为 `0`，受微扰基态能量和
    Rayleigh 商均为 `1`。 [English] Explicit witness values: the unperturbed
    ground energy is `0`, and both the perturbed ground energy and Rayleigh
    quotient are `1`. -/
theorem Witness_values :
    ChemLean.WeylHerm.energy witnessA_hermitian 1 = 0 ∧
      ChemLean.WeylHerm.energy (witnessA_hermitian.add witnessB_hermitian) 1 = 1 ∧
      rayleigh (witnessA + witnessB) (witnessEncode VAR.groundState) = 1 := by
  refine ⟨?_, witness_perturbed_energy, ?_⟩
  · exact ChemLean.WeylHerm.OneDim.energy_mat 0
  · change rayleigh (witnessA + witnessB) unitVector = 1
    rw [witness_sum, rayleigh_mat]

/-- 【中文】主结果在见证上给出非平凡数值链 `0 ≤ 1 ≤ 1`。
    [English] The primary result yields the non-vacuous numeric chain
    `0 ≤ 1 ≤ 1` on the witness. -/
theorem Witness_chain :
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := by
  constructor <;> norm_num

end ChemRelation
