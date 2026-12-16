import Definitions
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt

/-!
# DMET Schmidt bath and bath-orbital rank: proofs (TH-000223)

Auxiliary results:
* cardinality of the fragment determinant basis `Fintype.card (DetBasis n) = 2^n`;
* singular-value / Schmidt decomposition of a real wavefunction matrix
  (orthonormal fragment and bath states, zero-padded to `2^n` indexed terms);
* existence of `rank(D_AA)` linearly independent bath orbitals spanning the
  fragment one-particle RDM column space;
* rank lower bound for any finite product-state decomposition and concrete
  nontriviality witnesses.
-/

namespace DMET

open scoped InnerProductSpace
open Matrix

noncomputable section




lemma toEuclideanLin_single {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (j : κ) :
    (Matrix.toEuclideanLin A) (EuclideanSpace.single j (1 : ℝ)) =
      ∑ i, A i j • EuclideanSpace.single i (1 : ℝ) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hbj : (EuclideanSpace.basisFun κ ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) := by
    rw [show (EuclideanSpace.basisFun κ ℝ).toBasis j = EuclideanSpace.basisFun κ ℝ j from rfl]
    exact EuclideanSpace.basisFun_apply (ι := κ) (𝕜 := ℝ) j
  rw [← hbj, Matrix.toLin_self]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (EuclideanSpace.basisFun ι ℝ).toBasis i = EuclideanSpace.basisFun ι ℝ i from rfl]
  rw [EuclideanSpace.basisFun_apply (ι := ι) (𝕜 := ℝ) i]

lemma toEuclideanLin_apply_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    ((Matrix.toEuclideanLin A) (EuclideanSpace.single j (1 : ℝ))).ofLp i = A i j := by
  rw [toEuclideanLin_single]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, PiLp.ofLp_single]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    have hik : i ≠ k := Ne.symm hki
    simp [hik]
  · intro hi
    simp at hi


lemma inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x.ofLp i * y.ofLp i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_comm]

theorem exists_schmidt_decomposition (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    ∃ (lam : Fin (Fintype.card ι) → ℝ)
      (a : Fin (Fintype.card ι) → ι → ℝ)
      (b : Fin (Fintype.card ι) → κ → ℝ),
      (∀ α, 0 ≤ lam α) ∧
      OrthonormalFamily a ∧
      (∀ α β, lam α ≠ 0 → lam β ≠ 0 →
        ∑ j, b α j * b β j = if α = β then 1 else 0) ∧
      (∀ i j, A i j = ∑ α : Fin (Fintype.card ι), lam α * a α i * b α j) := by
  classical
  let E := EuclideanSpace ℝ ι
  let F := EuclideanSpace ℝ κ
  let T : F →ₗ[ℝ] E := Matrix.toEuclideanLin A
  let Ta : E →ₗ[ℝ] F := LinearMap.adjoint T
  let Rop : E →ₗ[ℝ] E := T ∘ₗ Ta
  have hSym : Rop.IsSymmetric := LinearMap.isSymmetric_self_comp_adjoint T
  let m := Fintype.card ι
  have hm : Module.finrank ℝ E = m := finrank_euclideanSpace
  let a0 : OrthonormalBasis (Fin m) ℝ E := hSym.eigenvectorBasis hm
  let mu : Fin m → ℝ := hSym.eigenvalues hm
  have hb_inner : ∀ i j, ⟪a0 i, a0 j⟫_ℝ = if i = j then (1:ℝ) else 0 := by
    intro i j
    exact (orthonormal_iff_ite.mp a0.orthonormal) i j
  have h_eig : ∀ i, Rop (a0 i) = mu i • a0 i := by
    intro i
    simp [Rop, mu, a0, m, hm, hSym]
  have h_inner_adj : ∀ i, ⟪Ta (a0 i), Ta (a0 i)⟫_ℝ = mu i := by
    intro i
    have h1 : ⟪a0 i, Rop (a0 i)⟫_ℝ = mu i := by
      rw [h_eig i, inner_smul_right, hb_inner i i]
      simp
    have h2 : ⟪a0 i, Rop (a0 i)⟫_ℝ = ⟪Ta (a0 i), Ta (a0 i)⟫_ℝ := by
      simp only [Rop, LinearMap.comp_apply]
      have h := LinearMap.adjoint_inner_right (A := Ta) (x := a0 i) (y := Ta (a0 i))
      rw [LinearMap.adjoint_adjoint] at h
      exact h
    rw [← h2, h1]
  have h_mu_nonneg : ∀ i, 0 ≤ mu i := by
    intro i
    rw [← h_inner_adj i, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have h_zero : ∀ i, mu i = 0 → Ta (a0 i) = 0 := by
    intro i hi
    have h := h_inner_adj i
    rw [hi] at h
    exact inner_self_eq_zero.mp h
  let sigma : Fin m → ℝ := fun i => Real.sqrt (mu i)
  have hsigma_nonneg : ∀ i, 0 ≤ sigma i := fun i => Real.sqrt_nonneg _
  have hsigma_sq : ∀ i, sigma i * sigma i = mu i := by
    intro i
    calc sigma i * sigma i = (sigma i)^2 := by ring
      _ = mu i := Real.sq_sqrt (h_mu_nonneg i)
  have hsigma_eq_zero : ∀ i, sigma i = 0 ↔ mu i = 0 := by
    intro i
    constructor
    · intro h; rw [← hsigma_sq i, h, mul_zero]
    · intro h; dsimp [sigma]; rw [h, Real.sqrt_zero]
  let v : Fin m → F := fun i => if sigma i = 0 then 0 else (sigma i)⁻¹ • Ta (a0 i)
  have hTa_decomp : ∀ i, Ta (a0 i) = sigma i • v i := by
    intro i
    by_cases hs : sigma i = 0
    · have hmui := (hsigma_eq_zero i).mp hs
      have hz := h_zero i hmui
      simp [v, hs, hz]
    · simp only [v, hs, if_false]
      rw [smul_smul]
      have hmul : sigma i * (sigma i)⁻¹ = 1 := mul_inv_cancel₀ hs
      rw [hmul, one_smul]
  have hTa_inner : ∀ i j, ⟪Ta (a0 i), Ta (a0 j)⟫_ℝ = if i = j then mu i else 0 := by
    intro i j
    have h1 : ⟪Ta (a0 i), Ta (a0 j)⟫_ℝ = ⟪a0 i, Rop (a0 j)⟫_ℝ := by
      simp only [Rop, LinearMap.comp_apply]
      have h := LinearMap.adjoint_inner_right (A := Ta) (x := a0 i) (y := Ta (a0 j))
      rw [LinearMap.adjoint_adjoint] at h
      exact h.symm
    rw [h1, h_eig j, inner_smul_right, hb_inner i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hv_inner : ∀ i j, sigma i ≠ 0 → sigma j ≠ 0 →
      ⟪v i, v j⟫_ℝ = if i = j then (1:ℝ) else 0 := by
    intro i j hi hj
    have hvi : v i = (sigma i)⁻¹ • Ta (a0 i) := by simp [v, hi]
    have hvj : v j = (sigma j)⁻¹ • Ta (a0 j) := by simp [v, hj]
    rw [hvi, hvj, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    rw [hTa_inner]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      rw [← hsigma_sq i]
      field_simp [hi]
    · simp [hij]
  let lam : Fin m → ℝ := sigma
  let a : Fin m → ι → ℝ := fun α => (a0 α).ofLp
  let b : Fin m → κ → ℝ := fun α => (v α).ofLp
  refine ⟨lam, a, b, ?_, ?_, ?_, ?_⟩
  · intro α; exact hsigma_nonneg α
  · intro α β
    rw [show (∑ i, a α i * a β i) = ⟪a0 α, a0 β⟫_ℝ from by
      rw [inner_eq_sum]]
    exact hb_inner α β
  · intro α β hα hβ
    rw [show (∑ j, b α j * b β j) = ⟪v α, v β⟫_ℝ from by
      rw [inner_eq_sum]]
    exact hv_inner α β hα hβ
  · intro i j
    rw [← toEuclideanLin_apply_entry A i j]
    let x : F := EuclideanSpace.single j (1 : ℝ)
    have hx : T x = ∑ k : Fin m, ⟪a0 k, T x⟫_ℝ • a0 k := by
      conv_lhs => rw [← OrthonormalBasis.sum_repr a0 (T x)]
      apply Finset.sum_congr rfl
      intro k hk
      rw [OrthonormalBasis.repr_apply_apply]
    rw [hx]
    simp only [WithLp.ofLp_sum (p := 2) (V := ι → ℝ), Finset.sum_apply, WithLp.ofLp_smul]
    apply Finset.sum_congr rfl
    intro k hk
    have hcoef : ⟪a0 k, T x⟫_ℝ = sigma k * (v k).ofLp j := by
      rw [← LinearMap.adjoint_inner_left T x (a0 k)]
      rw [hTa_decomp k]
      rw [inner_smul_left]
      simp only [RCLike.conj_to_real]
      have hsingle : ⟪v k, x⟫_ℝ = (v k).ofLp j := by
        dsimp [x]
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [hsingle]
    rw [hcoef]
    dsimp [a, b, lam]
    change (sigma k * (v k).ofLp j) * (a0 k).ofLp i =
      sigma k * (a0 k).ofLp i * (v k).ofLp j
    ring


/-! ## Fragment determinant basis cardinality -/

/-- The fragment many-body determinant basis has `2 ^ n` elements: `N_A = 2^n`. -/
theorem detBasis_card (n : ℕ) : Fintype.card (DetBasis n) = 2 ^ n := by
  simp [DetBasis, Fintype.card_fun]

/-- `manyBodyDim n` equals `2 ^ n`. -/
theorem manyBodyDim_eq_two_pow (n : ℕ) : manyBodyDim n = 2 ^ n := rfl

/-- The general SVD theorem specialized to the fragment determinant basis yields
a `SchmidtDecomposition` indexed by `Fin (manyBodyDim n) = Fin (2^n)`. -/
theorem exists_schmidtDecomposition {n : ℕ} {B : Type*} [Fintype B]
    (Ψ : Wavefunction n B) : Nonempty (SchmidtDecomposition Ψ) := by
  classical
  obtain ⟨lam, a, b, h1, h2, h3, h4⟩ :=
    exists_schmidt_decomposition (DetBasis n) B Ψ
  have hcard : Fintype.card (DetBasis n) = manyBodyDim n := detBasis_card n
  let e : Fin (Fintype.card (DetBasis n)) ≃ Fin (manyBodyDim n) := finCongr hcard
  refine ⟨{
    lam := fun α => lam (e.symm α)
    a := fun α => a (e.symm α)
    b := fun α => b (e.symm α)
    lam_nonneg := fun α => h1 (e.symm α)
    a_orthonormal := fun α β => by
      have hEq : (e.symm α = e.symm β) ↔ (α = β) := by simp
      have h := h2 (e.symm α) (e.symm β)
      simpa [hEq] using h
    b_orthonormal_on_support := fun α β hα hβ => by
      have hα' : lam (e.symm α) ≠ 0 := by simpa [e] using hα
      have hβ' : lam (e.symm β) ≠ 0 := by simpa [e] using hβ
      have hEq : (e.symm α = e.symm β) ↔ (α = β) := by simp
      have h := h3 (e.symm α) (e.symm β) hα' hβ'
      simpa [hEq] using h
    expand := fun i j => by
      rw [h4 i j]
      symm
      exact Equiv.sum_comp e.symm (fun β : Fin (Fintype.card (DetBasis n)) =>
        lam β * a β i * b β j)
  }⟩

/-! ## Fragment 1-RDM block rank and bath orbitals -/

/-- The fragment block rank `r = rank(D_AA)` is at most the number of fragment
spin orbitals `n`. -/
theorem bath_rank_le_spin_orbitals {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (D : OneParticleRDMBlock n 𝕜) : D.rank ≤ n := by
  simpa using Matrix.rank_le_card_height D

/-- Existence of `r = rank(D_AA)` linearly independent bath orbitals spanning
the column space of `D_AA` (the Slater-determinant bath construction). -/
theorem exists_bathOrbitals (n : ℕ) (𝕜 : Type*) [Field 𝕜]
    (D : OneParticleRDMBlock n 𝕜) : Nonempty (BathOrbitals n 𝕜 D) := by
  classical
  let S : Submodule 𝕜 (Fin n → 𝕜) := Submodule.span 𝕜 (Set.range D.col)
  have hfin : Module.finrank 𝕜 S = D.rank := by
    rw [Matrix.rank_eq_finrank_span_cols D]
  let bS0 : Module.Basis (Fin (Module.finrank 𝕜 S)) 𝕜 S := Module.finBasis 𝕜 S
  let bS : Module.Basis (Fin D.rank) 𝕜 S := bS0.reindex (finCongr hfin)
  let orb : Fin D.rank → (Fin n → 𝕜) := fun i => (bS i : Fin n → 𝕜)
  have hliS : LinearIndependent 𝕜 (fun i : Fin D.rank => bS i) := bS.linearIndependent
  have hli : LinearIndependent 𝕜 orb := by
    have h := hliS.map' (Submodule.subtype S) (by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      exact Subtype.ext hxy)
    simpa [orb, Function.comp_def] using h
  have hspan : Submodule.span 𝕜 (Set.range orb) = S := by
    have himg : Set.range orb = ((↑) : S → (Fin n → 𝕜)) '' (Set.range bS) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨bS i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    calc Submodule.span 𝕜 (Set.range orb)
        = Submodule.span 𝕜 (((↑) : S → (Fin n → 𝕜)) '' Set.range bS) := by rw [himg]
      _ = Submodule.map (Submodule.subtype S) (Submodule.span 𝕜 (Set.range bS)) := by
            exact (Submodule.span_image (f := Submodule.subtype S) (s := Set.range bS))
      _ = Submodule.map (Submodule.subtype S) ⊤ := by rw [bS.span_eq]
      _ = S := by rw [Submodule.map_top, Submodule.range_subtype]
  refine ⟨⟨D.rank, rfl, orb, hli, hspan⟩⟩

/-- Any bath-orbital family from the construction has `r ≤ n`. -/
theorem bathOrbitals_r_le {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    {D : OneParticleRDMBlock n 𝕜} (b : BathOrbitals n 𝕜 D) : b.r ≤ n := by
  rw [b.r_eq_rank]
  exact bath_rank_le_spin_orbitals D

/-- Strict separation of counts: the orbital rank `rank(D_AA)` is always
strictly smaller than the many-body determinant bound `2^n`. -/
theorem bath_rank_lt_detBound {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (D : OneParticleRDMBlock n 𝕜) : D.rank < 2 ^ n := by
  have hle : D.rank ≤ n := bath_rank_le_spin_orbitals D
  exact lt_of_le_of_lt hle Nat.lt_two_pow_self

/-! ## Schmidt-rank upper bound and rank lower bound -/

/-- The wavefunction coefficient matrix rank is at most the fragment determinant
bound `N_A = 2^n`. -/
theorem schmidt_rank_le_bathDetBound {n : ℕ} {B : Type*} [Fintype B]
    (Ψ : Wavefunction n B) : Ψ.rank ≤ 2 ^ n := by
  calc Ψ.rank ≤ Fintype.card (DetBasis n) := Matrix.rank_le_card_height Ψ
    _ = 2 ^ n := detBasis_card n

/-- Any exact expansion of `Ψ` as a sum of `r` fragment–bath product states
forces the coefficient-matrix rank to be at most `r`; hence `r = rank Ψ` is a
lower bound on the number of product terms. -/
theorem rank_le_of_product_decomposition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {Ψ : Matrix ι κ ℝ} {r : ℕ}
    (lam : Fin r → ℝ) (a : Fin r → ι → ℝ) (b : Fin r → κ → ℝ)
    (h : ∀ i j, Ψ i j = ∑ α : Fin r, lam α * a α i * b α j) :
    Ψ.rank ≤ r := by
  classical
  let A : Matrix ι (Fin r) ℝ := fun i α => a α i
  let C : Matrix (Fin r) κ ℝ := fun α j => lam α * b α j
  have hmul : Ψ = A * C := by
    ext i j
    rw [h i j, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro α hα
    simp [A, C]
    ring
  rw [hmul]
  calc (A * C).rank ≤ C.rank := Matrix.rank_mul_le_right A C
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_height C
    _ = r := Fintype.card_fin r

/-! ## Concrete nontriviality witnesses -/

/-- Concrete one-dimensional fragment matrix (`n = 1`) supported on the vacuum
determinant; its rank is at most one while `N_A = 2`. -/
def witnessPsi : Wavefunction 1 Unit :=
  fun i _ => if i = (fun _ : Fin 1 => false) then 1 else 0

def witnessLam : Fin 1 → ℝ := fun _ => 1
def witnessA : Fin 1 → DetBasis 1 → ℝ :=
  fun _ i => if i = (fun _ : Fin 1 => false) then 1 else 0
def witnessB : Fin 1 → Unit → ℝ := fun _ _ => 1

/-- The concrete witness matrix admits an exact one-term product decomposition. -/
theorem witnessPsi_decomposition :
    ∀ i j, witnessPsi i j = ∑ α : Fin 1, witnessLam α * witnessA α i * witnessB α j := by
  intro i j
  simp [witnessPsi, witnessLam, witnessA, witnessB]

/-- The concrete witness has rank at most one, strictly below the determinant
bound `2^1 = 2`: the Schmidt bound is not asserted to be saturated by every
bath. -/
theorem witnessPsi_rank_lt_two : witnessPsi.rank < 2 := by
  have hle : witnessPsi.rank ≤ 1 :=
    rank_le_of_product_decomposition (r := 1) witnessLam witnessA witnessB
      witnessPsi_decomposition
  norm_num at hle ⊢
  exact hle

/-- The fragment determinant basis cardinality is `2^2 = 4` for `n = 2`. -/
theorem witness_detBasis_card_two : Fintype.card (DetBasis 2) = 4 := by
  rw [detBasis_card 2]
  norm_num

/-- A concrete nonempty Schmidt decomposition exists for the witness matrix. -/
theorem witnessSchmidt_nonempty : Nonempty (SchmidtDecomposition witnessPsi) :=
  exists_schmidtDecomposition witnessPsi

end

end DMET
