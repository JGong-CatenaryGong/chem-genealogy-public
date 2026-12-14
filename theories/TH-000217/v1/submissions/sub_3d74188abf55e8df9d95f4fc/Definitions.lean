/-
  Definitions for TH-000217: Matrix Product State Variational Energy Bounds.

  TH-000217 定义层：有限维复 Hilbert 空间、Hermitian Hamilton 量的 Rayleigh 商、
  精确基态与基态能量、二分划分上的 Schmidt 矩阵与 Schmidt 秩、MPS 几何（所有
  二部划分的集合）、键维不超过 `M` 的归一化 MPS 流形，以及流形上的变分能量下确界
  `E_M`。能量约定复用 kernel `ChemLean.Kernel.Units`，基态能级记录复用
  `ChemLean.Kernel.Spectral.SpectralModel`。
-/
import ChemLean.Kernel.Spectral
import ChemLean.Kernel.Units
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators Matrix

namespace MPS

/-- Finite-dimensional state space over `ℂ` with basis indexed by `Fin D`. -/
abbrev State (D : ℕ) : Type := Fin D → ℂ

/-- Squared Euclidean norm `∑ᵢ |ψᵢ|²` as a real number. -/
noncomputable def normSq {D : ℕ} (ψ : State D) : ℝ :=
  ∑ i : Fin D, Complex.normSq (ψ i)

/-- Normalized pure state: `∑ᵢ |ψᵢ|² = 1`. -/
noncomputable def Normalized {D : ℕ} (ψ : State D) : Prop :=
  normSq ψ = 1

/-- Rayleigh quotient (real part) `⟨ψ|H|ψ⟩ = Re ∑ᵢⱼ ψ̄ᵢ Hᵢⱼ ψⱼ`. -/
noncomputable def expectation {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (ψ : State D) : ℝ :=
  (∑ i : Fin D, ∑ j : Fin D, star (ψ i) * H i j * ψ j).re

/-- Energy convention for the MPS variational model: real energies in coherent
    energy units; the additive scalar reference is fixed by `E_0 = ⟨ψ_0|H|ψ_0⟩`. -/
def mpsEnergyConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "E_M, E_0"
  unit := "coherent energy unit (SI joule or Hartree)"
  reference := "exact ground state ψ_0 with E_0 = ⟨ψ_0|H|ψ_0⟩"

/-- Kernel coherent-SI energy unit used as the dimensional reference. -/
def mpsEnergyUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.energy :=
  ChemLean.Kernel.SIUnit.joule

/-- A finite-dimensional quantum Hamiltonian with a distinguished exact ground
    state and ground-state energy.  `ground_le` is the variational principle
    over the full normalized Hilbert space; `spectrum` reuses the kernel
    `SpectralModel` interface with ground level `spectrum.energy 0 = groundEnergy`. -/
structure FiniteHamiltonian (D : ℕ) where
  dim_pos : 0 < D
  H : Matrix (Fin D) (Fin D) ℂ
  H_isHermitian : H.IsHermitian
  groundEnergy : ℝ
  groundState : State D
  groundState_normalized : Normalized groundState
  groundState_expectation : expectation H groundState = groundEnergy
  ground_le : ∀ ψ : State D, Normalized ψ → groundEnergy ≤ expectation H ψ
  spectrum : ChemLean.Kernel.SpectralModel
  spectrum_ground_eq : spectrum.energy 0 = groundEnergy

namespace FiniteHamiltonian

lemma spectrum_ground_le (sys : FiniteHamiltonian D) (n : ℕ) :
    sys.groundEnergy ≤ sys.spectrum.energy n := by
  rw [← sys.spectrum_ground_eq]
  exact sys.spectrum.ground_le_apply n

/-- Compatibility record: the finite-dimensional variational model instantiates
    the shared kernel `VariationalInterface` on its state type. -/
noncomputable def toVariationalInterface (sys : FiniteHamiltonian D) :
    ChemLean.Kernel.VariationalInterface (State D) where
  energy := sys.spectrum.energy
  ground_le := sys.spectrum.ground_le
  convention := sys.spectrum.convention
  energyExpectation := expectation sys.H
  wellBehaved := fun _ => True
  normalized := Normalized

lemma toVariationalInterface_normalized (sys : FiniteHamiltonian D) (ψ : State D) :
    (sys.toVariationalInterface).normalized ψ ↔ Normalized ψ := Iff.rfl

end FiniteHamiltonian

/-- A bipartition cut of the finite-dimensional Hilbert space into a left and a
    right factor, with an explicit reindexing equivalence of the computational
    basis onto the tensor-product basis. -/
structure BondCut (D : ℕ) where
  leftDim : ℕ
  rightDim : ℕ
  reindex : Fin D ≃ Fin leftDim × Fin rightDim

namespace BondCut

/-- The coefficient matrix of `ψ` reshaped as a `leftDim × rightDim` matrix
    across the cut.  Its matrix rank is the Schmidt rank of `ψ`. -/
noncomputable def schmidtMatrix {D : ℕ} (c : BondCut D) (ψ : State D) :
    Matrix (Fin c.leftDim) (Fin c.rightDim) ℂ :=
  fun i j => ψ (c.reindex.symm (i, j))

/-- Schmidt rank across the cut: matrix rank of the reshaped coefficient matrix. -/
noncomputable def schmidtRank {D : ℕ} (c : BondCut D) (ψ : State D) : ℕ :=
  (c.schmidtMatrix ψ).rank

/-- Explicit bond-dimension-`M` factorization (unused Schmidt channels are
    simply zero entries of the factor matrices). -/
noncomputable def HasFactorRank {D : ℕ} (c : BondCut D) (M : ℕ) (ψ : State D) : Prop :=
  ∃ L : Matrix (Fin c.leftDim) (Fin M) ℂ,
    ∃ R : Matrix (Fin M) (Fin c.rightDim) ℂ,
      c.schmidtMatrix ψ = L * R

/-- Zero-pad a left factor by appending `M₂ - M₁` zero bond channels. -/
noncomputable def padLeft {l M₁ M₂ : ℕ} (_h : M₁ ≤ M₂)
    (L : Matrix (Fin l) (Fin M₁) ℂ) : Matrix (Fin l) (Fin M₂) ℂ :=
  fun i j => if hj : (j : ℕ) < M₁ then L i ⟨(j : ℕ), hj⟩ else 0

/-- Zero-pad a right factor by appending `M₂ - M₁` zero bond channels. -/
noncomputable def padRight {M₁ M₂ r : ℕ} (_h : M₁ ≤ M₂)
    (R : Matrix (Fin M₁) (Fin r) ℂ) : Matrix (Fin M₂) (Fin r) ℂ :=
  fun j k => if hj : (j : ℕ) < M₁ then R ⟨(j : ℕ), hj⟩ k else 0

end BondCut

/-- Geometry of all bipartition cuts of a finite chain/state space. -/
structure MPSGeometry (D : ℕ) where
  numCuts : ℕ
  cuts : Fin numCuts → BondCut D

namespace MPSGeometry

/-- Maximum Schmidt rank of `ψ` over all bipartition cuts (supremum of the
    finite set of cut ranks; `0` when there are no cuts). -/
noncomputable def maxSchmidtRank {D : ℕ} (G : MPSGeometry D) (ψ : State D) : ℕ :=
  Finset.univ.sup (fun k : Fin G.numCuts => (G.cuts k).schmidtRank ψ)

lemma cut_rank_le_max {D : ℕ} (G : MPSGeometry D) (ψ : State D) (k : Fin G.numCuts) :
    (G.cuts k).schmidtRank ψ ≤ G.maxSchmidtRank ψ := by
  unfold maxSchmidtRank
  exact Finset.le_sup (s := Finset.univ) (f := fun k : Fin G.numCuts =>
    (G.cuts k).schmidtRank ψ) (Finset.mem_univ k)

/-- Normalized pure state with all bipartition Schmidt ranks at most `M`;
    equivalently, the pure-state matrix-product-state manifold of bond
    dimension `M` in canonical Schmidt form. -/
noncomputable def IsBondDimLE {D : ℕ} (G : MPSGeometry D) (M : ℕ) (ψ : State D) : Prop :=
  Normalized ψ ∧ ∀ k : Fin G.numCuts, (G.cuts k).schmidtRank ψ ≤ M

/-- Membership characterized by the maximum Schmidt rank. -/
lemma isBondDimLE_iff_maxSchmidtRank_le {D : ℕ} (G : MPSGeometry D) (M : ℕ) (ψ : State D) :
    G.IsBondDimLE M ψ ↔ Normalized ψ ∧ G.maxSchmidtRank ψ ≤ M := by
  unfold IsBondDimLE maxSchmidtRank
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    by_cases hne : (Finset.univ : Finset (Fin G.numCuts)).Nonempty
    · exact Finset.sup_le (fun k _ => h k)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun k => ?_⟩
    exact le_trans (cut_rank_le_max G ψ k) h

end MPSGeometry

/-- Energy values attained by normalized bond-dimension-`M` states. -/
noncomputable def energySet {D : ℕ} (sys : FiniteHamiltonian D) (G : MPSGeometry D)
    (M : ℕ) : Set ℝ :=
  { e : ℝ | ∃ ψ : State D, G.IsBondDimLE M ψ ∧ e = expectation sys.H ψ }

/-- Variational minimum energy over the entire bond-dimension-`M` MPS manifold:
    `E_M = inf_{ψ ∈ M_M} ⟨ψ|H|ψ⟩`. -/
noncomputable def manifoldEnergy {D : ℕ} (sys : FiniteHamiltonian D) (G : MPSGeometry D)
    (M : ℕ) : ℝ :=
  sInf (energySet sys G M)

end MPS
