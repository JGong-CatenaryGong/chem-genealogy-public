/-
  ChemLean.CASSCF — active one-particle reduced density matrix
  Proof layer: natural-orbital occupation numbers versus orbital-basis readouts.

  【中文】本文件证明：活性轨道酉变换 `Γ ↦ U Γ U†` 保持活性单粒子约化密度矩阵的特征多项式、
  迹与占据数谱；但轨道基下的对角元（一个"逐轨道读出"的候选）并不保持不变。后者用二轨道
  交换矩阵与 `diag(2,0)` 的具体反例给出。
  [English] This file proves that the active-orbital unitary transformation `Γ ↦ U Γ U†`
  preserves the characteristic polynomial, trace, and occupation-number spectrum of the active
  one-particle reduced density matrix; however, the diagonal entries in a chosen orbital basis
  (a candidate per-orbital readout) are not invariant. The latter is witnessed concretely by the
  two-orbital swap matrix acting on `diag(2,0)`.
-/
import Definitions
import Proofs.UnitaryAction

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】活性 1-RDM 的特征多项式在活性轨道酉变换下不变：
`charpoly (U Γ U†) = charpoly Γ`。证明用 `charpoly (AB) = charpoly (BA)` 与 `U† U = 1`。
[English] The characteristic polynomial of the active 1-RDM is invariant under active-orbital
unitary transformations: `charpoly (U Γ U†) = charpoly Γ`. The proof uses
`charpoly (AB) = charpoly (BA)` and `U† U = 1`. -/
theorem oneRDM_charpoly_invariant {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    (oneRDMConj U Γ).charpoly = Γ.charpoly := by
  unfold oneRDMConj
  calc (((U : Matrix (Fin m) (Fin m) ℂ) * Γ * star (U : Matrix (Fin m) (Fin m) ℂ)).charpoly)
      = ((((U : Matrix (Fin m) (Fin m) ℂ) * Γ) * star (U : Matrix (Fin m) (Fin m) ℂ)).charpoly) := rfl
    _ = ((star (U : Matrix (Fin m) (Fin m) ℂ) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * Γ)).charpoly) :=
        Matrix.charpoly_mul_comm _ _
    _ = (((star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) *
          Γ).charpoly) := by
        rw [Matrix.mul_assoc]
    _ = Γ.charpoly := by
        have h : (star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
          simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
        rw [h, Matrix.one_mul]

/-- 【中文】活性 1-RDM 的迹在活性轨道酉变换下不变。对物理的 1-RDM，迹等于活性电子数 `n`。
[English] The trace of the active 1-RDM is invariant under active-orbital unitary
transformations. For a physical 1-RDM the trace equals the number `n` of active electrons. -/
theorem oneRDM_trace_invariant {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (oneRDMConj U Γ) = Matrix.trace Γ := by
  unfold oneRDMConj
  rw [Matrix.trace_mul_cycle]
  have h : (star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
  rw [h, Matrix.one_mul]

/-- 【中文】占据数谱在活性轨道酉变换下不变。这是"活性自然轨道本征值是占据数"这一断言的
谱论内容：谱本身是酉不变量，而逐轨道对角读出不是。
[English] The occupation-number spectrum is invariant under active-orbital unitary
transformations. This is the spectral content of the statement that "active natural-orbital
eigenvalues are occupation numbers": the spectrum itself is a unitary invariant, whereas
per-orbital diagonal readouts are not. -/
theorem occupationSpectrum_invariant {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    occupationSpectrum (oneRDMConj U Γ) = occupationSpectrum Γ := by
  ext z
  simp [occupationSpectrum, oneRDM_charpoly_invariant U Γ]

/-- 【中文】具体的活性 1-RDM 例子：`diag(2,0)`，即第一个活性轨道占据数为 2、第二个为 0。
[English] A concrete active 1-RDM example: `diag(2,0)`, i.e. occupation number 2 in the first
active orbital and 0 in the second. -/
def exampleRDM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2, 0; 0, 0]

/-- 【中文】在交换基下，`diag(2,0)` 变换为 `diag(0,2)`，因此 `(0,0)` 对角元从 `2` 变为 `0`。
这给出"逐轨道读出依赖轨道基"的显式见证，对应卡片"活性轨道能量不是唯一可观测量"的
表示依赖性一面。
[English] In the swapped basis, `diag(2,0)` becomes `diag(0,2)`, so the `(0,0)` diagonal entry
changes from `2` to `0`. This gives an explicit witness that a per-orbital readout depends on the
orbital basis, corresponding to the representation-dependence side of the card's statement that
active orbital energies are not unique observables. -/
theorem diagonalReadout_not_invariant :
    (oneRDMConj swapUnitary exampleRDM) (0 : Fin 2) (0 : Fin 2) ≠
      exampleRDM (0 : Fin 2) (0 : Fin 2) := by
  norm_num [oneRDMConj, swapUnitary, swapMatrix, exampleRDM, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- 【中文】同一反例中，`(1,1)` 对角元从 `0` 变为 `2`。
[English] In the same counterexample, the `(1,1)` diagonal entry changes from `0` to `2`. -/
theorem diagonalReadout_swapped :
    (oneRDMConj swapUnitary exampleRDM) (1 : Fin 2) (1 : Fin 2) = 2 := by
  norm_num [oneRDMConj, swapUnitary, swapMatrix, exampleRDM, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- 【中文】尽管逐轨道读出改变，该例子的占据数谱仍不变；与 `diagonalReadout_not_invariant`
合起来说明"谱不变量"与"基依赖读出"的区别。
[English] Although the per-orbital readout changes, the occupation-number spectrum of this
example is unchanged; together with `diagonalReadout_not_invariant` this distinguishes the
spectral invariant from the basis-dependent readout. -/
theorem exampleRDM_spectrum_invariant :
    occupationSpectrum (oneRDMConj swapUnitary exampleRDM) = occupationSpectrum exampleRDM :=
  occupationSpectrum_invariant swapUnitary exampleRDM

end

end ChemLean.CASSCF
