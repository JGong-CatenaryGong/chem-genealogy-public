/-
  Relation artifact — bridge definitions and symbol mapping.

  Task: formal relation between

  * TH-000052, Slater Determinant (left, namespace `SD`), version 3,
    submission `sub_3f6f66142ce99d9c568fea72`; and
  * TH-000059, Closed-Shell Density-Matrix Formalism (right, namespace
    `CSDM`), version 3, submission `sub_5238bb2907afb2fc0405e887`.

  The bridge is the LCAO identification

    φ_i(r) = ∑_μ C_{μ i} χ_μ(r),                                    (B3)

  together with the orthonormality condition

    c_i† S c_j = ∑_{μν} c*_{μ i} S_{μν} c_{ν j} = δ_{ij},            (B1)

  which is the LCAO transcription of the left theory's premise gap G1
  (`∫ χ*_i χ_j dμ = δ_{ij}`, spin-orbitals orthonormal) to the finite basis
  used by the right theory.  `ChemRelation.integral_lcao_overlap` proves that,
  under the right theory's own convention structure `CSDM.DensityConventions`,
  the right integral of `φ*_i φ_j` is exactly `c_i† S c_j`; hence B1 and the
  left-shaped condition `∀ i j, ∫ φ*_i φ_j = δ_ij` are provably equivalent
  (`ChemRelation.orthonormal_iff_integral_delta`).
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

/-- **(B3) LCAO symbol mapping.**  The molecular orbital `i` built from the
finite basis `χ : Fin n → R → ℂ` with coefficient matrix `C`.

This is the dictionary between the right theory's coefficients `C` and the
spatial functions that would occupy the left theory's Slater determinant. -/
noncomputable def lcaoOrbital {R : Type} {n m : ℕ} (χ : Fin n → R → ℂ)
    (C : Fin n → Fin m → ℂ) (i : Fin m) (r : R) : ℂ :=
  ∑ μ : Fin n, C μ i * χ μ r

/-- The occupied-orbital Gram matrix in the overlap metric: `c_i† S c_j`. -/
def orbitalGram {n m : ℕ} (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (i j : Fin m) : ℂ :=
  ∑ μ : Fin n, ∑ ν : Fin n, star (C μ i) * S μ ν * C ν j

/-- **(B1) Bridge premise: orthonormal occupied orbitals in the overlap
metric.**  `c_i† S c_j = δ_ij`.

This is strictly stronger than the right theory's normalisation premise
`CSDM.OrbitalsNormalized` (which is only the diagonal `i = j` clause): see
`ChemRelation.normalized_not_orthonormal`.  It is the LCAO form of the left
theory's premise gap G1 (`∫ χ*_i χ_j dμ = δ_{ij}` for the occupied
spin-orbitals). -/
def OrbitalsOrthonormal {n m : ℕ} (C : Fin n → Fin m → ℂ)
    (S : Fin n → Fin n → ℂ) : Prop :=
  ∀ i j : Fin m, orbitalGram C S i j = if i = j then 1 else 0

/-- **(B2) The same condition written with the right theory's integral.**
`∀ i j, ∫ φ*_i φ_j = δ_ij`, where `∫` is the right theory's declared
complex-linear functional. -/
def IntegralOverlapDelta {R : Type} {n m : ℕ} (χ : Fin n → R → ℂ)
    (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : CSDM.DensityConventions χ S) : Prop :=
  ∀ i j : Fin m,
    hconv.integral (fun r => star (lcaoOrbital χ C i r) * lcaoOrbital χ C j r) =
      if i = j then 1 else 0

/-- Bridge datum for the concrete witness: one basis function on the one-point
space `Unit`, one occupied spatial orbital with coefficient `1`, and the
all-ones (hence `1`) overlap matrix.  The right theory's integral is evaluation
at the unique point of `Unit` (`CSDM.witnessEval`). -/
noncomputable def witnessBasis : Fin 1 → Unit → ℂ := fun _ _ => 1

/-- Coefficient matrix of the witness: one occupied orbital with `c = 1`. -/
noncomputable def witnessC : Fin 1 → Fin 1 → ℂ := fun _ _ => 1

/-- Overlap matrix of the witness basis: `S_{00} = ∫ χ*_0 χ_0 dμ = 1`. -/
noncomputable def witnessS : Fin 1 → Fin 1 → ℂ := fun _ _ => 1

/-- The right theory's convention structure instantiated on the witness: its
integral is point evaluation at `()`. -/
noncomputable def witnessConventions :
    CSDM.DensityConventions witnessBasis witnessS where
  integral := CSDM.witnessEval
  overlap_pairing := by
    intro μ ν
    fin_cases μ
    fin_cases ν
    simp [CSDM.witnessEval, witnessBasis, witnessS]
  overlap_symmetric := by
    intro μ ν
    rfl

end ChemRelation
