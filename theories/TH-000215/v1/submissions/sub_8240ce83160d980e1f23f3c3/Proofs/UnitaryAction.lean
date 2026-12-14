/-
  ChemLean.CASSCF — unitary action and energy invariance
  Proof layer: isometry and covariance.

  【中文】本文件证明：组态空间上的酉作用保持内积；协变 Hamilton 量下的期望值与 Rayleigh
  商能量在酉作用下不变。这些是主定理 `casscf_activeUnitary_invariance` 的分析核心。
  [English] This file proves that the unitary action on the configuration space preserves the
  inner product, and that expectation values and the Rayleigh-quotient energy are invariant
  under the unitary action with a covariant Hamiltonian. These are the analytic core of the
  primary theorem `casscf_activeUnitary_invariance`.
-/
import Definitions

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】酉作用是等距的：`⟪U Ψ, U Φ⟫ = ⟪Ψ, Φ⟫`。
[English] The unitary action is isometric: `⟪U Ψ, U Φ⟫ = ⟪Ψ, Φ⟫`. -/
theorem ciAction_inner (d : ℕ) (U : ActiveUnitary d) (Ψ Φ : CIState d) :
    inner ℂ (ciAction d U Ψ) (ciAction d U Φ) = inner ℂ Ψ Φ :=
  (ciAction d U).inner_map_map Ψ Φ

/-- 【中文】酉作用保持范数平方（等价地保持内积对角元）。
[English] The unitary action preserves the squared norm (equivalently, the diagonal of the
inner product). -/
theorem ciAction_inner_self (d : ℕ) (U : ActiveUnitary d) (Ψ : CIState d) :
    inner ℂ (ciAction d U Ψ) (ciAction d U Ψ) = inner ℂ Ψ Ψ :=
  ciAction_inner d U Ψ Ψ

/-- 【中文】酉作用是双射，因此完整组态空间在该作用下稳定。
[English] The unitary action is bijective, so the full configuration space is stable under it. -/
theorem ciAction_bijective (d : ℕ) (U : ActiveUnitary d) :
    Function.Bijective (ciAction d U) :=
  (ciAction d U).bijective

/-- 【中文】把活性轨道酉群在完整组态空间上的作用登记为 kernel 的对称性作用接口
`ChemLean.Kernel.SymmetryAction`。该接口只记录群与作用空间，不引入额外物理假设。
[English] Register the active-orbital unitary group action on the full configuration space as the
kernel symmetry-action interface `ChemLean.Kernel.SymmetryAction`. The interface records only the
group and the acted-on space and introduces no additional physical assumption. -/
def ciSymmetryAction (d : ℕ) :
    ChemLean.Kernel.SymmetryAction (ActiveUnitary d) (CIState d) where
  label := "active-orbital unitary group on the full CI space"

/-- 【中文】波函数范数平方是 kernel 意义下 `IsInvariantObservable` 的观测量：对任意活性酉
变换 `U` 与任意态 `Ψ`，`‖U Ψ‖² = ‖Ψ‖²`。这直接复用 kernel 的对称性不变量接口。
[English] The squared wavefunction norm is an `IsInvariantObservable` in the kernel sense: for
every active unitary `U` and every state `Ψ`, `‖U Ψ‖² = ‖Ψ‖²`. This directly reuses the kernel's
symmetry-invariant interface. -/
theorem norm_isInvariantObservable (d : ℕ) :
    ChemLean.Kernel.IsInvariantObservable (G := ActiveUnitary d) (X := CIState d)
      (fun Ψ => (inner ℂ Ψ Ψ).re) := by
  intro U Ψ
  change (inner ℂ (ciAction d U Ψ) (ciAction d U Ψ)).re = (inner ℂ Ψ Ψ).re
  rw [ciAction_inner_self]

/-- 【中文】协变 Hamilton 量下的期望值不变：
`⟪e Ψ, (e H e⁻¹)(e Ψ)⟫ = ⟪Ψ, H Ψ⟫`。
[English] Expectation values are invariant under a covariant Hamiltonian:
`⟪e Ψ, (e H e⁻¹)(e Ψ)⟫ = ⟪Ψ, H Ψ⟫`. -/
theorem expectation_covariant {d : ℕ} (e : CIState d ≃ₗᵢ[ℂ] CIState d)
    (H : CIOperator d) (Ψ : CIState d) :
    expectation (covariantHamiltonian e H) (e Ψ) = expectation H Ψ := by
  show inner ℂ (e Ψ) (e.conjStarAlgEquiv H (e Ψ)) = inner ℂ Ψ (H Ψ)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [show e.symm (e Ψ) = Ψ from e.symm_apply_apply Ψ]
  rw [LinearIsometryEquiv.inner_map_map]

/-- 【中文】Rayleigh 商能量在协变 Hamilton 量下不变。
[English] The Rayleigh-quotient energy is invariant under a covariant Hamiltonian. -/
theorem rayleighEnergy_conj {d : ℕ} (e : CIState d ≃ₗᵢ[ℂ] CIState d)
    (H : CIOperator d) (Ψ : CIState d) :
    rayleighEnergy (covariantHamiltonian e H) (e Ψ) = rayleighEnergy H Ψ := by
  unfold rayleighEnergy
  rw [expectation_covariant]
  rw [LinearIsometryEquiv.inner_map_map]

/-- 【中文】在完整 CI 模型 `M` 下，任意活性轨道酉变换 `U` 与协变 Hamilton 量
`M.covariant U H` 使 CASSCF 能量不变：
`E(M.act U Ψ, M.covariant U H) = E(Ψ, H)`。
[English] Under a full-CI model `M`, every active-orbital unitary `U` together with the
covariant Hamiltonian `M.covariant U H` leaves the CASSCF energy invariant:
`E(M.act U Ψ, M.covariant U H) = E(Ψ, H)`. -/
theorem energy_invariant_of_model {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (H : CIOperator d) (Ψ : CIState d) :
    rayleighEnergy (M.covariant U H) (M.act U Ψ) = rayleighEnergy H Ψ :=
  rayleighEnergy_conj (M.act U) H Ψ

/-- 【中文】更强形式：不仅能量，任意协变可观测量的期望值在完整 CI 模型的活性酉作用下不变。
这是"波函数作为 Hilbert 空间中的态不变"的可操作表述：所有协变矩阵元一致。
[English] Stronger form: not only the energy, but the expectation value of every covariant
observable is invariant under the active unitary action of a full-CI model. This is the
operational formulation of "the wavefunction is unchanged as an element of Hilbert space": all
covariant matrix elements agree. -/
theorem observable_equivariance {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (A : CIOperator d) (Ψ : CIState d) :
    expectation (M.covariant U A) (M.act U Ψ) = expectation A Ψ :=
  expectation_covariant (M.act U) A Ψ

/-- 【中文】协变变换保持自伴性：若 `H` 自伴，则 `e H e⁻¹` 自伴。因此协变 Hamilton 量仍是
物理上合法的 Hamilton 量。
[English] Covariant transformation preserves self-adjointness: if `H` is self-adjoint then so is
`e H e⁻¹`. Hence the covariant Hamiltonian remains a physically admissible Hamiltonian. -/
theorem covariant_isSelfAdjoint {d : ℕ} (e : CIState d ≃ₗᵢ[ℂ] CIState d)
    {H : CIOperator d} (hH : IsSelfAdjoint H) :
    IsSelfAdjoint (covariantHamiltonian e H) := by
  rw [covariantHamiltonian]
  change star (e.conjStarAlgEquiv H) = e.conjStarAlgEquiv H
  rw [show star (e.conjStarAlgEquiv H) = e.conjStarAlgEquiv (star H) from
    (map_star e.conjStarAlgEquiv H).symm]
  rw [show star H = H from hH]

end

end ChemLean.CASSCF
