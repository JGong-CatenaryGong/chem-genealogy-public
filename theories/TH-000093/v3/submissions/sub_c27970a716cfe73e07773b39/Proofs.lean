import Definitions

/-!
# Lindblad master equation: auxiliary lemmas

Trace and Hermiticity bookkeeping for the Lindblad generator.
-/

noncomputable section

namespace LIND

open Matrix

variable {n m : ℕ}

/-! ## Trace of the commutator and of the Hamiltonian term -/

lemma trace_comm_eq_zero (H ρ : Mat n) : (comm H ρ).trace = 0 := by
  rw [comm, Matrix.trace_sub, Matrix.trace_mul_comm H ρ, sub_self]

lemma trace_hamTerm_eq_zero (H ρ : Mat n) : (hamTerm H ρ).trace = 0 := by
  rw [hamTerm, Matrix.trace_smul, trace_comm_eq_zero, smul_zero]

/-! ## Trace of a single dissipator -/

lemma trace_sandwich (L ρ : Mat n) : (L * ρ * Lᴴ).trace = (Lᴴ * L * ρ).trace := by
  rw [Matrix.trace_mul_comm (L * ρ) Lᴴ, ← Matrix.mul_assoc]

lemma trace_right_eq (L ρ : Mat n) : (ρ * (Lᴴ * L)).trace = (Lᴴ * L * ρ).trace := by
  rw [Matrix.trace_mul_comm ρ (Lᴴ * L), Matrix.mul_assoc]

lemma trace_dissTerm_eq_zero (L ρ : Mat n) : (dissTerm L ρ).trace = 0 := by
  rw [dissTerm, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, trace_sandwich,
    trace_right_eq, smul_eq_mul]
  ring

/-- The matrix trace is additive, as a bundled additive monoid homomorphism. -/
lemma trace_sum_matrix (F : Fin m → Mat n) :
    (∑ k, F k).trace = ∑ k, (F k).trace :=
  map_sum (Matrix.traceAddMonoidHom (Fin n) ℂ) F Finset.univ

lemma trace_dissTermSum_eq_zero (Ls : Fin m → Mat n) (ρ : Mat n) :
    (dissTermSum Ls ρ).trace = 0 := by
  rw [dissTermSum, trace_sum_matrix]
  exact Finset.sum_eq_zero (fun k _ => trace_dissTerm_eq_zero (Ls k) ρ)

/-! ## Hermiticity -/

lemma conjTranspose_conj_self (L : Mat n) : (Lᴴ * L)ᴴ = Lᴴ * L := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma conjTranspose_sandwich (L ρ : Mat n) (hρ : IsHermitianMat ρ) :
    (L * ρ * Lᴴ)ᴴ = L * ρ * Lᴴ := by
  show ((L * ρ) * Lᴴ)ᴴ = (L * ρ) * Lᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ, Matrix.mul_assoc]

lemma conjTranspose_anticomm (L ρ : Mat n) (hρ : IsHermitianMat ρ) :
    (Lᴴ * L * ρ + ρ * (Lᴴ * L))ᴴ = ρ * (Lᴴ * L) + Lᴴ * L * ρ := by
  set K : Mat n := Lᴴ * L with hK
  have hKadj : Kᴴ = K := by rw [hK]; exact conjTranspose_conj_self L
  have h1 : (K * ρ)ᴴ = ρ * K := by rw [Matrix.conjTranspose_mul, hKadj, hρ]
  have h2 : (ρ * K)ᴴ = K * ρ := by rw [Matrix.conjTranspose_mul, hKadj, hρ]
  rw [Matrix.conjTranspose_add, h1, h2]

lemma isHermitian_dissTerm (L ρ : Mat n) (hρ : IsHermitianMat ρ) :
    IsHermitianMat (dissTerm L ρ) := by
  show (dissTerm L ρ)ᴴ = dissTerm L ρ
  rw [dissTerm, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    conjTranspose_sandwich L ρ hρ, conjTranspose_anticomm L ρ hρ]
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [hstar, add_comm]

lemma isHermitian_dissTermSum (Ls : Fin m → Mat n) (ρ : Mat n) (hρ : IsHermitianMat ρ) :
    IsHermitianMat (dissTermSum Ls ρ) := by
  show (dissTermSum Ls ρ)ᴴ = dissTermSum Ls ρ
  rw [dissTermSum, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun k _ => isHermitian_dissTerm (Ls k) ρ hρ)

lemma conjTranspose_comm (H ρ : Mat n) (hH : IsHermitianMat H) (hρ : IsHermitianMat ρ) :
    (comm H ρ)ᴴ = -comm H ρ := by
  show ((H * ρ) - ρ * H)ᴴ = -((H * ρ) - ρ * H)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH, hρ,
    neg_sub]

lemma isHermitian_hamTerm (H ρ : Mat n) (hH : IsHermitianMat H) (hρ : IsHermitianMat ρ) :
    IsHermitianMat (hamTerm H ρ) := by
  show (hamTerm H ρ)ᴴ = hamTerm H ρ
  rw [hamTerm, Matrix.conjTranspose_smul, conjTranspose_comm H ρ hH hρ]
  have hstar : star (-Complex.I) = Complex.I := by simp
  rw [hstar, smul_neg, neg_smul]

lemma isHermitian_lindblad (H : Mat n) (Ls : Fin m → Mat n) (ρ : Mat n)
    (hH : IsHermitianMat H) (hρ : IsHermitianMat ρ) :
    IsHermitianMat (lindblad H Ls ρ) := by
  show (lindblad H Ls ρ)ᴴ = lindblad H Ls ρ
  rw [lindblad, Matrix.conjTranspose_add, isHermitian_hamTerm H ρ hH hρ,
    isHermitian_dissTermSum Ls ρ hρ]

end LIND
