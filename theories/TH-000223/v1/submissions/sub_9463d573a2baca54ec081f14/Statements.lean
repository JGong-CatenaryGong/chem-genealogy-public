import Definitions
import Proofs

/-!
# DMET Schmidt bath and bath-orbital rank: main statements (TH-000223)

The module states the two distinct DMET counts of the theory card:

1. `schmidt_bath_bound`: the fragment–environment wavefunction matrix `Ψ` admits
   an exact Schmidt/SVD decomposition with at most `N_A = 2^n` fragment–bath
   product terms (zero-padded to `Fin (2^n)` coefficients);
2. `slater_bath_orbital_rank`: in the Slater-determinant bath construction the
   number of bath orbitals is `r = rank(D_AA)`, with `r ≤ n`, and those orbitals
   are linearly independent and span the fragment one-particle RDM block column
   space.

`orbital_rank_strictly_below_detBound` proves that the two counts are strictly
different (`rank(D_AA) < 2^n`), so they are never equal. `main_theorem` bundles
these claims together with the rank bound `Ψ.rank ≤ 2^n`.
-/

namespace DMET

/-- **Schmidt bath bound**: every fragment–environment wavefunction matrix `Ψ`
admits an exact decomposition into `N_A = 2^n` indexed fragment–bath product
terms (with zero-padded zero coefficients when needed). -/
theorem schmidt_bath_bound {n : ℕ} {B : Type*} [Fintype B]
    (Ψ : Wavefunction n B) :
    ∃ d : SchmidtDecomposition Ψ,
      (∀ α, 0 ≤ d.lam α) ∧
      (∀ i j, Ψ i j =
        ∑ α : Fin (2 ^ n), d.lam α * d.a α i * d.b α j) := by
  obtain ⟨d⟩ := exists_schmidtDecomposition Ψ
  exact ⟨d, d.lam_nonneg, fun i j => d.expand i j⟩

/-- **Bath-orbital rank**: for any fragment block `D_AA` of the one-particle
reduced density matrix, there exist `r = rank(D_AA)` linearly independent bath
orbitals spanning its column space, and `r ≤ n`. -/
theorem slater_bath_orbital_rank (n : ℕ) (𝕜 : Type*) [Field 𝕜]
    (D : OneParticleRDMBlock n 𝕜) :
    ∃ b : BathOrbitals n 𝕜 D, b.r = D.rank ∧ b.r ≤ n := by
  obtain ⟨b⟩ := exists_bathOrbitals n 𝕜 D
  exact ⟨b, b.r_eq_rank, bathOrbitals_r_le b⟩

/-- The fragment many-body determinant basis has `2^n` elements. -/
theorem determinant_bound_cardinality (n : ℕ) :
    Fintype.card (DetBasis n) = 2 ^ n :=
  detBasis_card n

/-- The orbital rank is at most the number `n` of fragment spin orbitals. -/
theorem orbital_rank_le_spin_orbitals {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (D : OneParticleRDMBlock n 𝕜) : D.rank ≤ n :=
  bath_rank_le_spin_orbitals D

/-- The two counts are strictly different: `rank(D_AA) < 2^n`. -/
theorem orbital_rank_strictly_below_detBound {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (D : OneParticleRDMBlock n 𝕜) : D.rank < 2 ^ n :=
  bath_rank_lt_detBound D

/-- The coefficient-matrix rank of any fragment–environment wavefunction is at
most the Schmidt bound `2^n`. -/
theorem schmidt_rank_upper_bound {n : ℕ} {B : Type*} [Fintype B]
    (Ψ : Wavefunction n B) : Ψ.rank ≤ 2 ^ n :=
  schmidt_rank_le_bathDetBound Ψ

/-- Lower bound for exact product-state expansions: any exact expansion into `r`
fragment–bath product states forces `Ψ.rank ≤ r`. -/
theorem product_expansion_rank_lower_bound {n : ℕ} {B : Type*} [Fintype B]
    [DecidableEq B] {Ψ : Wavefunction n B} {r : ℕ}
    (lam : Fin r → ℝ) (a : Fin r → DetBasis n → ℝ) (b : Fin r → B → ℝ)
    (h : ∀ i j, Ψ i j = ∑ α : Fin r, lam α * a α i * b α j) :
    Ψ.rank ≤ r :=
  rank_le_of_product_decomposition lam a b h

/-- The bound is not saturated by every wavefunction: the concrete one-term
witness has rank strictly below `2 = card (DetBasis 1)`. -/
theorem witness_bound_not_saturated :
    witnessPsi.rank < Fintype.card (DetBasis 1) := by
  have h := witnessPsi_rank_lt_two
  rw [detBasis_card 1]
  norm_num at h ⊢
  exact h

/-- Concrete nonempty Schmidt decomposition for the witness matrix. -/
theorem witness_schmidt_decomposition_nonempty :
    Nonempty (SchmidtDecomposition witnessPsi) :=
  witnessSchmidt_nonempty

/-- Concrete nonempty bath-orbital family for the unit `1 × 1` RDM block. -/
theorem witness_bath_orbitals_nonempty :
    Nonempty (BathOrbitals 1 ℝ (1 : OneParticleRDMBlock 1 ℝ)) :=
  exists_bathOrbitals 1 ℝ 1

/-- Main bundle of the theory card: Schmidt bath determinant bound via SVD,
bath-orbital rank `r = rank(D_AA) ≤ n`, strict inequality between the two
counts, and the coefficient-matrix rank bound. -/
theorem main_theorem (n : ℕ) (B : Type*) [Fintype B] (Ψ : Wavefunction n B)
    (𝕜 : Type*) [Field 𝕜] (D : OneParticleRDMBlock n 𝕜) :
    (∃ d : SchmidtDecomposition Ψ,
      (∀ i j, Ψ i j =
        ∑ α : Fin (2 ^ n), d.lam α * d.a α i * d.b α j)) ∧
    (∃ b : BathOrbitals n 𝕜 D, b.r = D.rank ∧ b.r ≤ n) ∧
    Fintype.card (DetBasis n) = 2 ^ n ∧
    D.rank < 2 ^ n ∧
    Ψ.rank ≤ 2 ^ n := by
  obtain ⟨d⟩ := exists_schmidtDecomposition Ψ
  obtain ⟨b⟩ := exists_bathOrbitals n 𝕜 D
  exact ⟨⟨d, fun i j => d.expand i j⟩, ⟨b, b.r_eq_rank, bathOrbitals_r_le b⟩,
    detBasis_card n, bath_rank_lt_detBound D, schmidt_rank_le_bathDetBound Ψ⟩

end DMET
