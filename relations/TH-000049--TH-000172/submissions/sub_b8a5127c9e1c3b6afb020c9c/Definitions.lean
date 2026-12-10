/-
  ChemRelation — bridge definitions for TH-000049 (Variational Theorem) and
  TH-000172 (Weyl's inequality for Hermitian Hamiltonians).

  【中文】共享候选空间由左端展开模型 `M`、右端有限维 Hermitian 矩阵
  `A = H₀`、`B = H'`、一个左端许可试探态 `φ`，以及编码映射
  `encode : State → EuclideanSpace ℂ (Fin N)` 组成。三个桥前提分别要求
  编码后的试探态归一化、左端基态能量等于右端受微扰基态能量 `E₁(A+B)`、
  左端变分期望等于右端受微扰 Rayleigh 商。所有桥前提都是显式命题，不是公理。

  [English] The shared candidate space consists of a left expansion model `M`,
  right finite-dimensional Hermitian matrices `A = H₀` and `B = H'`, an
  admissible left trial state `φ`, and an encoding map
  `encode : State → EuclideanSpace ℂ (Fin N)`. Three bridge premises require
  the encoded trial state to be normalized, the left ground energy to equal
  the right perturbed ground energy `E₁(A+B)`, and the left variational
  expectation to equal the right perturbed Rayleigh quotient. Every bridge
  premise is an explicit proposition,
  never an axiom.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open Matrix
open scoped ComplexConjugate InnerProductSpace

/-- 【中文】有限维复 Hermitian 矩阵在向量 `ψ` 上的实 Rayleigh 商。
    [English] The real Rayleigh quotient of a finite-dimensional complex
    Hermitian matrix at `ψ`. -/
noncomputable def rayleigh {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (ψ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (⟪ψ, A.toEuclideanLin ψ⟫_ℂ).re

/-- 【中文】桥前提 B1：编码保持所选试探态的归一化。
    [English] Bridge B1: the encoding preserves normalization of the selected
    trial state. -/
def NormalizedEncoding {State : Type*} {N : ℕ} (φ : State)
    (encode : State → EuclideanSpace ℂ (Fin N)) : Prop :=
  ‖encode φ‖ = 1

/-- 【中文】桥前提 B2：左端展开模型描述受微扰哈密顿量，故其零级基态能量
    与右端 `E₁(A+B)` 相同。 [English] Bridge B2: the left expansion model
    describes the perturbed Hamiltonian, so its level-zero ground energy is
    the right `E₁(A+B)`. -/
def GroundEnergyIdentification {State : Type*} (M : VAR.ExpansionModel State)
    {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : Prop :=
  M.energy 0 = ChemLean.WeylHerm.energy (hA.add hB) 1

/-- 【中文】桥前提 B3：左端变分期望与右端受微扰矩阵 `A+B` 的 Rayleigh 商相同。
    [English] Bridge B3: the left variational expectation is the Rayleigh
    quotient of the right perturbed matrix `A+B`. -/
def TrialExpectationIdentification {State : Type*} (M : VAR.ExpansionModel State)
    {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (φ : State)
    (encode : State → EuclideanSpace ℂ (Fin N)) : Prop :=
  M.energyExpectation φ = rayleigh (A + B) (encode φ)

/-- 【中文】完整桥：B1、B2、B3 的合取。主定理把它作为显式假设。
    [English] Full bridge: the conjunction of B1, B2 and B3. The main theorem
    takes it as an explicit hypothesis. -/
def VariationalWeylBridge {State : Type*} (M : VAR.ExpansionModel State)
    {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (φ : State)
    (encode : State → EuclideanSpace ℂ (Fin N)) : Prop :=
  NormalizedEncoding φ encode ∧
    GroundEnergyIdentification M hA hB ∧
      TrialExpectationIdentification M A B φ encode

end ChemRelation
