/-
  TH-000059 — main results and concrete nontriviality witnesses.

  Primary declaration: `CSDM.closed_shell_trace_identity`.
-/
import Proofs.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace CSDM

open scoped BigOperators

/-- **Main result.**  Under the explicit convention fields and the explicit
orbital-normalisation hypothesis, the integrated density equals the card's
trace $\sum_{\mu\nu}P_{\mu\nu}S_{\nu\mu}$, and that trace equals $2m=N$ for a
closed shell with $m$ occupied spatial orbitals.

No Fock-matrix construction, self-consistency, positivity or basis-set
completeness is used. -/
theorem closed_shell_trace_identity {R : Type} {n m : ℕ}
    (χ : Fin n → R → ℂ) (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : DensityConventions χ S) (hn : OrbitalsNormalized C S) :
    hconv.integral (densityFunction χ (densityMatrix C)) =
        (∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S ν μ) ∧
    (∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S ν μ) = (2 * m : ℂ) := by
  constructor
  · calc
      hconv.integral (densityFunction χ (densityMatrix C))
          = ∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S μ ν :=
              integral_density_eq_forward χ C S hconv
      _ = (2 * m : ℂ) := forward_sum_eq_two_mul_occ C S hn
      _ = ∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S ν μ :=
              (trace_sum_eq_two_mul_occ C S hconv.overlap_symmetric hn).symm
  · exact trace_sum_eq_two_mul_occ C S hconv.overlap_symmetric hn

/-- Proposition-level packaging of $P=P^\dagger$ for relation analysis. -/
theorem density_matrix_hermitian_statement {n m : ℕ} (C : Fin n → Fin m → ℂ) :
    IsHermitian (densityMatrix C) :=
  densityMatrix_hermitian C

/-! ### Concrete witness: one basis function occupied, identity overlap

The witness uses a two-dimensional real basis, one occupied orbital with
coefficients $(1,0)$, and evaluation at the single point of `Unit` as the
linear integral.  It realises $P_{00}=2$, $\operatorname{Tr}(PS)=2=N$, so the
main theorem is instantiated at a nonzero, non-vacuous point. -/

/-- Evaluation at the unique point of `Unit`, as a complex-linear functional. -/
noncomputable def witnessEval : (Unit → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun f => f ()
  map_add' := by intro f g; rfl
  map_smul' := by intro c f; rfl

/-- Two real basis functions on a one-point space, both equal to $1$; their
overlap matrix is therefore the all-ones matrix. -/
noncomputable def witnessChi : Fin 2 → Unit → ℂ :=
  fun _ _ => 1

/-- The all-ones overlap matrix $\langle\chi_\mu|\chi_\nu\rangle=1$. -/
noncomputable def witnessS : Fin 2 → Fin 2 → ℂ :=
  fun _ _ => 1

/-- One occupied orbital with coefficients $(1,0)$. -/
noncomputable def witnessC : Fin 2 → Fin 1 → ℂ :=
  fun μ _ => if μ = 0 then 1 else 0

/-- The declared pairing reproduces the all-ones overlap. -/
lemma witness_overlap_pairing : ∀ μ ν : Fin 2,
    witnessEval (fun r => star (witnessChi μ r) * witnessChi ν r) = witnessS μ ν := by
  intro μ ν
  simp [witnessEval, witnessChi, witnessS]

/-- The all-ones overlap is symmetric. -/
lemma witness_overlap_symmetric : ∀ μ ν : Fin 2, witnessS ν μ = witnessS μ ν := by
  intro μ ν
  rfl

/-- Concrete convention structure for the witness. -/
noncomputable def witnessConventions : DensityConventions witnessChi witnessS where
  integral := witnessEval
  overlap_pairing := witness_overlap_pairing
  overlap_symmetric := witness_overlap_symmetric

/-- The occupied coefficient vector is normalised: $c^\dagger S c=1$. -/
lemma witness_normalized : OrbitalsNormalized witnessC witnessS := by
  intro i
  fin_cases i
  norm_num [OrbitalsNormalized, witnessC, witnessS]

/-- The witness density matrix is nonzero: $P_{00}=2$. -/
theorem witness_densityMatrix_nonzero : densityMatrix witnessC 0 0 ≠ 0 := by
  norm_num [densityMatrix, witnessC]

/-- The witness trace is exactly $2$, not $0/0$. -/
theorem witness_trace_numeric :
    (∑ μ : Fin 2, ∑ ν : Fin 2, densityMatrix witnessC μ ν * witnessS ν μ) = (2 : ℂ) := by
  norm_num [densityMatrix, witnessC, witnessS]

/-- The main theorem instantiated on the concrete witness. -/
theorem witness_closed_shell_trace_identity :
    witnessConventions.integral (densityFunction witnessChi (densityMatrix witnessC)) =
        (∑ μ : Fin 2, ∑ ν : Fin 2, densityMatrix witnessC μ ν * witnessS ν μ) ∧
    (∑ μ : Fin 2, ∑ ν : Fin 2, densityMatrix witnessC μ ν * witnessS ν μ) = (2 : ℂ) := by
  simpa using
    (closed_shell_trace_identity witnessChi witnessC witnessS witnessConventions witness_normalized)

/-- A non-normalised coefficient $(2,0)$: the trace becomes $8$ instead of $2$,
so the normalisation hypothesis is genuinely load-bearing. -/
noncomputable def witnessCbad : Fin 2 → Fin 1 → ℂ :=
  fun μ _ => if μ = 0 then 2 else 0

/-- The bad coefficient vector violates $c^\dagger S c=1$. -/
theorem witness_bad_not_normalized : ¬ OrbitalsNormalized witnessCbad witnessS := by
  intro h
  have h0 := h 0
  norm_num [OrbitalsNormalized, witnessCbad, witnessS, Fin.sum_univ_two,
    Complex.conj_ofNat] at h0

/-- For the bad coefficient vector the trace is $8 = 2\\cdot 2^2$, not $N=2$. -/
theorem witness_bad_trace_numeric :
    (∑ μ : Fin 2, ∑ ν : Fin 2, densityMatrix witnessCbad μ ν * witnessS ν μ) = (8 : ℂ) := by
  norm_num [densityMatrix, witnessCbad, witnessS, Fin.sum_univ_two,
    Complex.conj_ofNat]

end CSDM
