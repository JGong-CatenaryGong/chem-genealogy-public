import Proofs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Lindblad master equation: main results

Trace preservation of both the Hamiltonian and the dissipative part, Hermiticity
preservation, and the density-matrix corollary, plus two worked qubit computations
that pin down the generator on explicit matrices.
-/

noncomputable section

namespace LIND

open Matrix

variable {n m : ℕ}

/-- The full generator is traceless: `d Tr ρ/dt = 0` for the linearised flow. -/
theorem trace_lindblad_eq_zero (H : Mat n) (Ls : Fin m → Mat n) (ρ : Mat n) :
    (lindblad H Ls ρ).trace = 0 := by
  rw [lindblad, Matrix.trace_add, trace_hamTerm_eq_zero, trace_dissTermSum_eq_zero, add_zero]

/-- A traceless perturbation never changes the trace. -/
theorem trace_perturbation (G ρ : Mat n) (t : ℝ) (hG : G.trace = 0) :
    (ρ + (t : ℂ) • G).trace = ρ.trace := by
  rw [Matrix.trace_add, Matrix.trace_smul, hG, smul_zero, add_zero]

/-- A density matrix perturbed along the generator keeps unit trace. -/
theorem isDensity_trace_one (H : Mat n) (Ls : Fin m → Mat n) (ρ : Mat n)
    (hρ : IsDensity ρ) (t : ℝ) :
    (ρ + (t : ℂ) • lindblad H Ls ρ).trace = 1 := by
  rw [trace_perturbation _ _ t (trace_lindblad_eq_zero H Ls ρ), hρ.2]

/-- A density matrix perturbed along the generator stays a density matrix. -/
theorem isDensity_perturbation (H : Mat n) (Ls : Fin m → Mat n) (ρ : Mat n)
    (hH : IsHermitianMat H) (hρ : IsDensity ρ) (t : ℝ) :
    IsDensity (ρ + (t : ℂ) • lindblad H Ls ρ) := by
  refine ⟨?_, isDensity_trace_one H Ls ρ hρ t⟩
  show (ρ + (t : ℂ) • lindblad H Ls ρ)ᴴ = ρ + (t : ℂ) • lindblad H Ls ρ
  have ht : star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hρ.1,
    isHermitian_lindblad H Ls ρ hH hρ.1, ht]

/-- Two-level Hamiltonian `σ_x`. -/
def sigmaX : Mat 2 := !![0, 1; 1, 0]

/-- Ground-state projector `|0⟩⟨0|`. -/
def proj0 : Mat 2 := !![1, 0; 0, 0]

/-- Lowering operator `σ_- = |0⟩⟨1|`. -/
def sigmaMinus : Mat 2 := !![0, 1; 0, 0]

/-- Excited-state projector `|1⟩⟨1|`. -/
def proj1 : Mat 2 := !![0, 0; 0, 1]

end LIND

namespace LIND.Card

open Matrix

variable {n m : ℕ}

/-- Main result: the Lindblad generator is traceless and Hermiticity preserving. -/
theorem card_lindblad (H : Mat n) (Ls : Fin m → Mat n) (ρ : Mat n)
    (hH : IsHermitianMat H) (hρ : IsHermitianMat ρ) :
    (lindblad H Ls ρ).trace = 0 ∧ IsHermitianMat (lindblad H Ls ρ) :=
  ⟨trace_lindblad_eq_zero H Ls ρ, isHermitian_lindblad H Ls ρ hH hρ⟩

/-- The Hamiltonian part alone is traceless. -/
theorem card_trace_hamTerm (H ρ : Mat n) : (hamTerm H ρ).trace = 0 :=
  trace_hamTerm_eq_zero H ρ

/-- The dissipative part alone is traceless. -/
theorem card_trace_dissipator (Ls : Fin m → Mat n) (ρ : Mat n) :
    (dissTermSum Ls ρ).trace = 0 :=
  trace_dissTermSum_eq_zero Ls ρ

/-- Worked value of the Hamiltonian term on a qubit: `-i[σ_x,|0⟩⟨0|] = i σ_y`. -/
theorem hamTerm_qubit_witness :
    hamTerm LIND.sigmaX LIND.proj0 = !![0, Complex.I; -Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hamTerm, comm, LIND.sigmaX, LIND.proj0, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]

/-- The main hypotheses are satisfiable: the qubit generator on `|0⟩⟨0|` is Hermitian
and traceless, so the main result is not vacuous. -/
theorem card_lindblad_qubit_witness :
    (lindblad LIND.sigmaX (fun _ : Fin 1 => LIND.sigmaMinus) LIND.proj0).trace = 0
      ∧ IsHermitianMat (lindblad LIND.sigmaX (fun _ : Fin 1 => LIND.sigmaMinus) LIND.proj0) := by
  refine card_lindblad _ _ _ ?_ ?_
  · show (LIND.sigmaX)ᴴ = LIND.sigmaX
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LIND.sigmaX, Matrix.conjTranspose_apply]
  · show (LIND.proj0)ᴴ = LIND.proj0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LIND.proj0, Matrix.conjTranspose_apply]

end LIND.Card
