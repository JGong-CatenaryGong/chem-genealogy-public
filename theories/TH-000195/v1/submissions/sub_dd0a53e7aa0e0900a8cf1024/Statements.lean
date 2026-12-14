import Definitions
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Density matrices and von Neumann entropy: statements and proofs (TH-000195)

This file contains the main theorems and their supporting lemmas.  The
finite-dimensional Hilbert space is `Fin d → ℂ` with `d > 0`; density
operators are `DMVN.DensityOperator d`, entropy is
`DMVN.vonNeumannEntropy` built from the eigenvalues of the underlying
Hermitian matrix, and unitary conjugation is `DMVN.unitaryConjugate`.
-/

open scoped Matrix ComplexOrder
open ChemLean.Kernel

namespace DMVN

noncomputable section

/-! ## Spectral data of density operators -/

lemma eigenvalues_nonneg {d : ℕ} (ρ : DensityOperator d) (i : Fin d) :
    0 ≤ eigenvalues ρ i :=
  ρ.posSemidef.eigenvalues_nonneg i

lemma sum_eigenvalues_eq_one {d : ℕ} (ρ : DensityOperator d) :
    ∑ i : Fin d, eigenvalues ρ i = 1 := by
  have htrace := ρ.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.trace_eq_one] at htrace
  -- htrace : (1 : ℂ) = ∑ i, ↑(eigenvalues ρ i)
  have hcast : ((∑ i : Fin d, eigenvalues ρ i : ℝ) : ℂ) = (1 : ℂ) := by
    rw [Complex.ofReal_sum]
    exact htrace.symm
  exact Complex.ofReal_injective hcast

lemma eigenvalue_le_one {d : ℕ} (ρ : DensityOperator d) (i : Fin d) :
    eigenvalues ρ i ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => eigenvalues_nonneg ρ j) (Finset.mem_univ i)
  simpa [sum_eigenvalues_eq_one ρ] using h

theorem spectral_decomposition {d : ℕ} (ρ : DensityOperator d) :
    ρ.matrix =
      (eigenvectorUnitary ρ : CMatrix d) *
        Matrix.diagonal (fun i => ((eigenvalues ρ i : ℝ) : ℂ)) *
        star (eigenvectorUnitary ρ : CMatrix d) := by
  have h := ρ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def, eigenvalues, eigenvectorUnitary] using h

/-- Spectral decomposition written as the weighted sum of rank-one projectors
    `ρ = ∑ i, λ_i |i⟩⟨i|`, where `|i⟩` is the `i`-th eigenvector column. -/
theorem spectral_decomposition_sum {d : ℕ} (ρ : DensityOperator d) :
    ρ.matrix = ∑ i : Fin d, (((eigenvalues ρ i : ℝ) : ℂ)) •
      pureStateMatrix (fun k => (eigenvectorUnitary ρ : CMatrix d) k i) := by
  rw [spectral_decomposition ρ]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    pureStateMatrix, Matrix.vecMulVec_apply, Matrix.star_apply, Matrix.sum_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_assoc, mul_comm]
  · intro x _ hxi
    simp [hxi]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem spectral_data {d : ℕ} (ρ : DensityOperator d) :
    (∀ i : Fin d, 0 ≤ eigenvalues ρ i) ∧
    (∀ i : Fin d, eigenvalues ρ i ≤ 1) ∧
    (∑ i : Fin d, eigenvalues ρ i = 1) ∧
    (∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      ρ.matrix = (U : CMatrix d) *
        Matrix.diagonal (fun i => ((eigenvalues ρ i : ℝ) : ℂ)) *
        star (U : CMatrix d)) := by
  refine ⟨eigenvalues_nonneg ρ, eigenvalue_le_one ρ, sum_eigenvalues_eq_one ρ, ?_⟩
  exact ⟨eigenvectorUnitary ρ, spectral_decomposition ρ⟩

/-! ## Purity and rank-one pure states -/

lemma mul_self_eq_conj_diagonal_sq {d : ℕ} (ρ : DensityOperator d) :
    ρ.matrix * ρ.matrix =
      (eigenvectorUnitary ρ : CMatrix d) *
        Matrix.diagonal (fun i => (((eigenvalues ρ i) ^ 2 : ℝ) : ℂ)) *
        star (eigenvectorUnitary ρ : CMatrix d) := by
  have hspec := spectral_decomposition ρ
  set U : CMatrix d := (eigenvectorUnitary ρ : CMatrix d) with hU
  set D : CMatrix d :=
    Matrix.diagonal (fun i => ((eigenvalues ρ i : ℝ) : ℂ)) with hD
  have hUU : star U * U = 1 := by
    simpa [hU] using Unitary.coe_star_mul_self (eigenvectorUnitary ρ)
  calc
    ρ.matrix * ρ.matrix = (U * D * star U) * (U * D * star U) := by rw [hspec]
    _ = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * D * (1 : CMatrix d) * D * star U := by rw [hUU]
    _ = U * (D * D) * star U := by
          simp only [Matrix.mul_assoc, mul_one]
    _ = U * Matrix.diagonal (fun i => (((eigenvalues ρ i) ^ 2 : ℝ) : ℂ)) * star U := by
          congr 2
          rw [hD, Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          simp [pow_two]

theorem purity_eq_sum_sq_eigenvalues {d : ℕ} (ρ : DensityOperator d) :
    purity ρ = ∑ i : Fin d, (eigenvalues ρ i) ^ 2 := by
  unfold purity
  rw [mul_self_eq_conj_diagonal_sq]
  set U : CMatrix d := (eigenvectorUnitary ρ : CMatrix d)
  have hUU : star U * U = 1 := by
    simpa [U] using Unitary.coe_star_mul_self (eigenvectorUnitary ρ)
  rw [Matrix.trace_mul_cycle]
  rw [hUU, one_mul, Matrix.trace_diagonal]
  -- take real part of the cast sum
  have hre : ((∑ i : Fin d, (((eigenvalues ρ i) ^ 2 : ℝ) : ℂ))).re =
      ∑ i : Fin d, (eigenvalues ρ i) ^ 2 := by
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_re _
  exact hre

theorem isPure_iff_eigenvalues_sq_eq {d : ℕ} (ρ : DensityOperator d) :
    IsPure ρ ↔ ∀ i : Fin d, (eigenvalues ρ i) ^ 2 = eigenvalues ρ i := by
  let e := Unitary.conjStarAlgAut ℂ (CMatrix d) (eigenvectorUnitary ρ)
  let D : CMatrix d := Matrix.diagonal
    (RCLike.ofReal ∘ eigenvalues ρ)
  have hspec : ρ.matrix = e D := by
    simpa [e, D, eigenvalues, eigenvectorUnitary] using ρ.isHermitian.spectral_theorem
  constructor
  · intro hp i
    have h' : e (D * D) = e D := by
      rw [map_mul]
      simpa [IsPure, hspec] using hp
    have hD : D * D = D := e.injective h'
    change Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ) *
      Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ) =
        Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ) at hD
    rw [Matrix.diagonal_mul_diagonal] at hD
    have hdiag := Matrix.diagonal_eq_diagonal_iff.mp hD
    have hi := congrArg Complex.re (hdiag i)
    change (Complex.ofReal (eigenvalues ρ i) * Complex.ofReal (eigenvalues ρ i)).re =
      (Complex.ofReal (eigenvalues ρ i)).re at hi
    simpa [Complex.ofReal_mul, pow_two] using hi
  · intro hsq
    unfold IsPure
    rw [hspec, ← map_mul]
    congr 1
    rw [show D = Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ) from rfl]
    rw [Matrix.diagonal_mul_diagonal]
    apply (Matrix.diagonal_eq_diagonal_iff).mpr
    intro i
    have hi := hsq i
    simp only [Function.comp_apply]
    -- (λ_i : ℂ) * (λ_i : ℂ) = (λ_i : ℂ)
    have hc : ((eigenvalues ρ i : ℝ) : ℂ) * ((eigenvalues ρ i : ℝ) : ℂ) =
        ((eigenvalues ρ i : ℝ) : ℂ) := by
      have h2 : ((eigenvalues ρ i ^ 2 : ℝ) : ℂ) = ((eigenvalues ρ i : ℝ) : ℂ) :=
        congrArg (fun x : ℝ => (x : ℂ)) hi
      simpa [pow_two] using h2
    exact hc

lemma purity_le_one {d : ℕ} (ρ : DensityOperator d) :
    purity ρ ≤ 1 := by
  rw [purity_eq_sum_sq_eigenvalues]
  calc
    (∑ i : Fin d, (eigenvalues ρ i) ^ 2) ≤ ∑ i : Fin d, eigenvalues ρ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 := eigenvalues_nonneg ρ i
      have h1 := eigenvalue_le_one ρ i
      have hnonneg : 0 ≤ eigenvalues ρ i * (1 - eigenvalues ρ i) :=
        mul_nonneg h0 (sub_nonneg.mpr h1)
      nlinarith
    _ = 1 := sum_eigenvalues_eq_one ρ

lemma sum_sq_eq_one_iff {d : ℕ} (ρ : DensityOperator d) :
    (∑ i : Fin d, (eigenvalues ρ i) ^ 2) = 1 ↔
      ∀ i : Fin d, (eigenvalues ρ i) ^ 2 = eigenvalues ρ i := by
  constructor
  · intro h
    have hsum := sum_eigenvalues_eq_one ρ
    have hdiff : ∑ i : Fin d,
        (eigenvalues ρ i - (eigenvalues ρ i) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, h]
      ring
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ eigenvalues ρ i - (eigenvalues ρ i) ^ 2 := by
      intro i _
      have h0 := eigenvalues_nonneg ρ i
      have h1 := eigenvalue_le_one ρ i
      have hm := mul_nonneg h0 (sub_nonneg.mpr h1)
      nlinarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    intro i
    have hi := hall i (Finset.mem_univ i)
    linarith
  · intro h
    calc
      (∑ i : Fin d, (eigenvalues ρ i) ^ 2) = ∑ i : Fin d, eigenvalues ρ i :=
        Finset.sum_congr rfl fun i _ => h i
      _ = 1 := sum_eigenvalues_eq_one ρ

theorem purity_eq_one_iff_isPure {d : ℕ} (ρ : DensityOperator d) :
    purity ρ = 1 ↔ IsPure ρ := by
  rw [purity_eq_sum_sq_eigenvalues, sum_sq_eq_one_iff]
  exact (isPure_iff_eigenvalues_sq_eq ρ).symm

theorem purity_eq_one_iff_tr_sq_eq_one {d : ℕ} (ρ : DensityOperator d) :
    ((ρ.matrix * ρ.matrix).trace).re = 1 ↔ IsPure ρ := by
  have h := purity_eq_one_iff_isPure ρ
  simpa [purity] using h

theorem isMixed_iff_purity_lt_one {d : ℕ} (ρ : DensityOperator d) :
    IsMixed ρ ↔ purity ρ < 1 := by
  constructor
  · intro hm
    have hle := purity_le_one ρ
    have hne : purity ρ ≠ 1 := fun h => hm ((purity_eq_one_iff_isPure ρ).mp h)
    exact lt_of_le_of_ne hle hne
  · intro hlt hp
    have h1 : purity ρ = 1 := (purity_eq_one_iff_isPure ρ).mpr hp
    linarith

/-! ## Rank-one pure-state representation -/

lemma pureStateMatrix_posSemidef {d : ℕ} (ψ : CVector d) :
    (pureStateMatrix ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

lemma pureStateMatrix_isHermitian {d : ℕ} (ψ : CVector d) :
    (pureStateMatrix ψ).IsHermitian :=
  (pureStateMatrix_posSemidef ψ).isHermitian

lemma trace_pureStateMatrix {d : ℕ} (ψ : CVector d) :
    (pureStateMatrix ψ).trace = inner ψ ψ := by
  simp only [pureStateMatrix, inner, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm (ψ i) (star (ψ i))

lemma pureStateMatrix_mul_self {d : ℕ} (ψ : CVector d) :
    pureStateMatrix ψ * pureStateMatrix ψ = inner ψ ψ • pureStateMatrix ψ := by
  ext i j
  simp only [pureStateMatrix, inner, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.star_apply]
  ring

lemma pureStateMatrix_idempotent {d : ℕ} (ψ : CVector d) (hψ : IsNormalized ψ) :
    pureStateMatrix ψ * pureStateMatrix ψ = pureStateMatrix ψ := by
  rw [pureStateMatrix_mul_self, hψ, one_smul]

/-- The rank-one matrix `|ψ⟩⟨ψ|` of a normalized vector is a density operator. -/
def mkPureDensity {d : ℕ} (ψ : CVector d) (hψ : IsNormalized ψ) : DensityOperator d where
  matrix := pureStateMatrix ψ
  isHermitian := pureStateMatrix_isHermitian ψ
  posSemidef := pureStateMatrix_posSemidef ψ
  trace_eq_one := by
    rw [trace_pureStateMatrix]
    exact hψ

lemma pureStateMatrix_column {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (j : Fin d) :
    pureStateMatrix (fun i => (U : CMatrix d) i j) =
      (U : CMatrix d) *
        Matrix.diagonal (fun i : Fin d => if i = j then (1 : ℂ) else 0) *
        star (U : CMatrix d) := by
  ext a b
  simp only [pureStateMatrix, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.star_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem isPure_iff_exists_normalized_pureState {d : ℕ} (ρ : DensityOperator d) :
    IsPure ρ ↔ ∃ ψ : CVector d, IsNormalized ψ ∧ ρ.matrix = pureStateMatrix ψ := by
  constructor
  · intro hp
    have hsq := (isPure_iff_eigenvalues_sq_eq ρ).mp hp
    have h01 : ∀ i : Fin d, eigenvalues ρ i = 0 ∨ eigenvalues ρ i = 1 := by
      intro i
      have h0 := eigenvalues_nonneg ρ i
      have h2 := hsq i
      rcases eq_or_lt_of_le h0 with hz | hpos
      · exact Or.inl hz.symm
      · exact Or.inr (by nlinarith)
    have hex : ∃ j : Fin d, eigenvalues ρ j = 1 := by
      by_contra h
      push_neg at h
      have hzero : ∀ i : Fin d, eigenvalues ρ i = 0 := by
        intro i
        rcases h01 i with h0 | h1
        · exact h0
        · exact absurd h1 (h i)
      have hsum := sum_eigenvalues_eq_one ρ
      rw [Finset.sum_eq_zero (fun i _ => hzero i)] at hsum
      norm_num at hsum
    obtain ⟨j, hj⟩ := hex
    have hother : ∀ i : Fin d, i ≠ j → eigenvalues ρ i = 0 := by
      intro i hij
      have hsum := sum_eigenvalues_eq_one ρ
      have hsplit : eigenvalues ρ j +
          ∑ k ∈ (Finset.univ : Finset (Fin d)).erase j, eigenvalues ρ k = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        exact hsum
      have hnonneg_erase : ∀ k ∈ (Finset.univ : Finset (Fin d)).erase j,
          0 ≤ eigenvalues ρ k := fun k _ => eigenvalues_nonneg ρ k
      have hle : eigenvalues ρ i ≤
          ∑ k ∈ (Finset.univ : Finset (Fin d)).erase j, eigenvalues ρ k :=
        Finset.single_le_sum hnonneg_erase
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have hsum_erase : ∑ k ∈ (Finset.univ : Finset (Fin d)).erase j,
          eigenvalues ρ k = 0 := by linarith
      have hle0 : eigenvalues ρ i ≤ 0 := by
        rw [← hsum_erase]
        exact hle
      exact le_antisymm hle0 (eigenvalues_nonneg ρ i)
    let ψ : CVector d := fun i => (eigenvectorUnitary ρ : CMatrix d) i j
    have hnorm : IsNormalized ψ := by
      unfold IsNormalized inner
      have hUU : star (eigenvectorUnitary ρ : CMatrix d) *
          (eigenvectorUnitary ρ : CMatrix d) = 1 :=
        Unitary.coe_star_mul_self (eigenvectorUnitary ρ)
      have hjj := congrFun (congrFun hUU j) j
      simpa [ψ, Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, mul_comm] using hjj
    refine ⟨ψ, hnorm, ?_⟩
    have hD : Matrix.diagonal (fun i : Fin d => ((eigenvalues ρ i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin d => if i = j then (1 : ℂ) else 0) := by
      apply (Matrix.diagonal_eq_diagonal_iff).mpr
      intro i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp [hij, hother i hij]
    rw [spectral_decomposition ρ, hD]
    exact (pureStateMatrix_column (eigenvectorUnitary ρ) j).symm
  · rintro ⟨ψ, hψ, hmat⟩
    unfold IsPure
    rw [hmat, pureStateMatrix_idempotent ψ hψ]


/-! ## Von Neumann entropy bounds and extrema -/

lemma negMulLog_eq_zero_iff {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.negMulLog x = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    rw [Real.negMulLog_eq_neg] at h
    have hxlog : x * Real.log x = 0 := neg_eq_zero.mp h
    rcases mul_eq_zero.mp hxlog with hx | hlog
    · exact Or.inl hx
    · rcases Real.log_eq_zero.mp hlog with hxz | hx1 | hneg
      · exact Or.inl hxz
      · exact Or.inr hx1
      · linarith
  · rintro (rfl | rfl) <;> simp [Real.negMulLog]

theorem entropy_nonneg {d : ℕ} (C : PhysicalConstants) (ρ : DensityOperator d) :
    0 ≤ vonNeumannEntropy C ρ := by
  unfold vonNeumannEntropy
  apply mul_nonneg (le_of_lt C.kB_pos)
  exact Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (eigenvalues_nonneg ρ i) (eigenvalue_le_one ρ i)

theorem entropy_eq_zero_iff_pure {d : ℕ} (C : PhysicalConstants)
    (ρ : DensityOperator d) :
    vonNeumannEntropy C ρ = 0 ↔ IsPure ρ := by
  unfold vonNeumannEntropy
  have hmul : C.kB * (∑ i : Fin d, Real.negMulLog (eigenvalues ρ i)) = 0 ↔
      ∑ i : Fin d, Real.negMulLog (eigenvalues ρ i) = 0 := by
    constructor
    · intro h
      rcases mul_eq_zero.mp h with hk | hs
      · exact absurd hk (ne_of_gt C.kB_pos)
      · exact hs
    · intro h
      rw [h, mul_zero]
  rw [hmul]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ Real.negMulLog (eigenvalues ρ i) := fun i _ =>
    Real.negMulLog_nonneg (eigenvalues_nonneg ρ i) (eigenvalue_le_one ρ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro hzero
    apply (isPure_iff_eigenvalues_sq_eq ρ).mpr
    intro i
    have h01 : eigenvalues ρ i = 0 ∨ eigenvalues ρ i = 1 :=
      (negMulLog_eq_zero_iff (eigenvalues_nonneg ρ i) (eigenvalue_le_one ρ i)).mp
        (hzero i (Finset.mem_univ i))
    rcases h01 with h | h <;> simp [h]
  · intro hp
    have hsq := (isPure_iff_eigenvalues_sq_eq ρ).mp hp
    intro i _
    have h01 : eigenvalues ρ i = 0 ∨ eigenvalues ρ i = 1 := by
      have h0 := eigenvalues_nonneg ρ i
      rcases eq_or_lt_of_le h0 with hz | hpos
      · exact Or.inl hz.symm
      · exact Or.inr (by nlinarith [hsq i, hpos])
    rcases h01 with h | h <;> simp [h, Real.negMulLog]

lemma sum_negMulLog_le_log {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ)
    (h0 : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    ∑ i, Real.negMulLog (lam i) ≤ Real.log (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
  let w : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
  have hwpos : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 < w i := by
    intro i _
    exact inv_pos.mpr hdR
  have hwsum : ∑ i : Fin d, w i = 1 := by
    simp [w, Finset.sum_const, Fintype.card_fin, hdne]
  have havg : ∑ i : Fin d, w i • lam i = (d : ℝ)⁻¹ := by
    calc
      ∑ i : Fin d, w i • lam i = ∑ i : Fin d, (d : ℝ)⁻¹ * lam i := by
        simp [w, smul_eq_mul]
      _ = (d : ℝ)⁻¹ * ∑ i : Fin d, lam i := by
        rw [Finset.mul_sum]
      _ = (d : ℝ)⁻¹ := by rw [hsum, mul_one]
  have hjensen := Real.convexOn_mul_log.map_sum_le
    (t := (Finset.univ : Finset (Fin d))) (w := w) (p := lam)
    (fun i hi => le_of_lt (hwpos i hi)) hwsum
    (fun i _ => Set.mem_Ici.mpr (h0 i))
  have hloginv : Real.log ((d : ℝ)⁻¹) = -Real.log (d : ℝ) := Real.log_inv _
  have hleft : ((d : ℝ)⁻¹) * Real.log ((d : ℝ)⁻¹) =
      -((d : ℝ)⁻¹ * Real.log (d : ℝ)) := by
    rw [hloginv]
    ring
  have hright : ∑ i : Fin d, w i • (lam i * Real.log (lam i)) =
      (d : ℝ)⁻¹ * ∑ i : Fin d, lam i * Real.log (lam i) := by
    simp [w, smul_eq_mul, Finset.mul_sum]
  rw [havg, hleft, hright] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hdR)
  have h1 : (d : ℝ) * -((d : ℝ)⁻¹ * Real.log (d : ℝ)) = -Real.log (d : ℝ) := by
    field_simp [hdne]
  have h2 : (d : ℝ) * ((d : ℝ)⁻¹ * ∑ i : Fin d, lam i * Real.log (lam i)) =
      ∑ i : Fin d, lam i * Real.log (lam i) := by
    field_simp [hdne]
  rw [h1, h2] at hmul
  have hneg : ∑ i : Fin d, Real.negMulLog (lam i) =
      -∑ i : Fin d, lam i * Real.log (lam i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.negMulLog_eq_neg]
  linarith

lemma sum_negMulLog_eq_log_iff {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ)
    (h0 : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    ∑ i, Real.negMulLog (lam i) = Real.log (d : ℝ) ↔
      ∀ i : Fin d, lam i = (d : ℝ)⁻¹ := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
  let w : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
  have hwpos : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 < w i := by
    intro i _
    exact inv_pos.mpr hdR
  have hwsum : ∑ i : Fin d, w i = 1 := by
    simp [w, Finset.sum_const, Fintype.card_fin, hdne]
  have havg : ∑ i : Fin d, w i • lam i = (d : ℝ)⁻¹ := by
    calc
      ∑ i : Fin d, w i • lam i = ∑ i : Fin d, (d : ℝ)⁻¹ * lam i := by
        simp [w, smul_eq_mul]
      _ = (d : ℝ)⁻¹ * ∑ i : Fin d, lam i := by
        rw [Finset.mul_sum]
      _ = (d : ℝ)⁻¹ := by rw [hsum, mul_one]
  have hloginv : Real.log ((d : ℝ)⁻¹) = -Real.log (d : ℝ) := Real.log_inv _
  have hright : ∑ i : Fin d, w i • (lam i * Real.log (lam i)) =
      (d : ℝ)⁻¹ * ∑ i : Fin d, lam i * Real.log (lam i) := by
    simp [w, smul_eq_mul, Finset.mul_sum]
  have hneg : ∑ i : Fin d, Real.negMulLog (lam i) =
      -∑ i : Fin d, lam i * Real.log (lam i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.negMulLog_eq_neg]
  constructor
  · intro h
    have hSlog : ∑ i : Fin d, lam i * Real.log (lam i) = -Real.log (d : ℝ) := by
      rw [hneg] at h
      linarith
    have heq : (fun x : ℝ => x * Real.log x) (∑ i : Fin d, w i • lam i) =
        ∑ i : Fin d, w i • (fun x : ℝ => x * Real.log x) (lam i) := by
      rw [havg, hright, hSlog]
      change ((d : ℝ)⁻¹) * Real.log ((d : ℝ)⁻¹) =
        (d : ℝ)⁻¹ * (-Real.log (d : ℝ))
      rw [hloginv]
    have hpairs := (Real.strictConvexOn_mul_log.map_sum_eq_iff_of_pos
      (t := (Finset.univ : Finset (Fin d))) (w := w) (p := lam)
      (fun i hi => hwpos i hi) hwsum
      (fun i _ => Set.mem_Ici.mpr (h0 i))).mp heq
    let i0 : Fin d := ⟨0, hd⟩
    have hsum_const : ∑ i : Fin d, lam i = (d : ℝ) * lam i0 := by
      calc
        ∑ i : Fin d, lam i = ∑ i : Fin d, lam i0 :=
          Finset.sum_congr rfl fun i _ =>
            hpairs (Finset.mem_univ i) (Finset.mem_univ i0)
        _ = (d : ℝ) * lam i0 := by
          simp [Finset.sum_const, Fintype.card_fin]
    have hmul_one : (d : ℝ) * lam i0 = 1 := by
      rw [← hsum_const, hsum]
    have hlam0 : lam i0 = (d : ℝ)⁻¹ := by
      field_simp [hdne] at hmul_one ⊢
      linarith
    intro i
    rw [hpairs (Finset.mem_univ i) (Finset.mem_univ i0), hlam0]
  · intro hall
    calc
      ∑ i : Fin d, Real.negMulLog (lam i)
          = ∑ _i : Fin d, ((d : ℝ)⁻¹ * Real.log (d : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hall i]
            change Real.negMulLog ((d : ℝ)⁻¹) = (d : ℝ)⁻¹ * Real.log (d : ℝ)
            rw [Real.negMulLog_eq_neg]
            change -(((d : ℝ)⁻¹) * Real.log ((d : ℝ)⁻¹)) =
              (d : ℝ)⁻¹ * Real.log (d : ℝ)
            rw [hloginv]
            ring
      _ = (d : ℝ) * ((d : ℝ)⁻¹ * Real.log (d : ℝ)) := by
            simp [Finset.sum_const, Fintype.card_fin]
      _ = Real.log (d : ℝ) := by
            field_simp [hdne]

theorem entropy_le_max {d : ℕ} (hd : 0 < d) (C : PhysicalConstants)
    (ρ : DensityOperator d) :
    vonNeumannEntropy C ρ ≤ C.kB * Real.log (d : ℝ) := by
  unfold vonNeumannEntropy
  apply mul_le_mul_of_nonneg_left _ (le_of_lt C.kB_pos)
  exact sum_negMulLog_le_log hd (eigenvalues ρ) (eigenvalues_nonneg ρ)
    (sum_eigenvalues_eq_one ρ)

lemma eigenvalues_eq_inv_of_matrix_eq_inv_smul_one {d : ℕ}
    (ρ : DensityOperator d)
    (hmat : ρ.matrix = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix d)) :
    ∀ i : Fin d, eigenvalues ρ i = (d : ℝ)⁻¹ := by
  let e := Unitary.conjStarAlgAut ℂ (CMatrix d) (eigenvectorUnitary ρ)
  let D : CMatrix d := Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ)
  have hspec : ρ.matrix = e D := by
    simpa [e, D, eigenvalues, eigenvectorUnitary] using ρ.isHermitian.spectral_theorem
  have hD : D = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix d) := by
    have h : e D = e ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix d)) := by
      rw [show e D = ρ.matrix from hspec.symm, hmat]
      simp only [map_smul, map_one]
    exact e.injective h
  have hDdiag : Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ) =
      Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
    rw [show Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ) = D from rfl, hD]
    ext i j
    by_cases hij : i = j
    · subst i
      simp [Matrix.one_apply]
    · simp [hij, Matrix.one_apply]
  intro i
  have hi := (Matrix.diagonal_eq_diagonal_iff.mp hDdiag) i
  exact Complex.ofReal_injective hi

theorem entropy_eq_max_iff {d : ℕ} (hd : 0 < d) (C : PhysicalConstants)
    (ρ : DensityOperator d) :
    vonNeumannEntropy C ρ = C.kB * Real.log (d : ℝ) ↔
      ρ.matrix = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix d) := by
  unfold vonNeumannEntropy
  have hkBne : C.kB ≠ 0 := ne_of_gt C.kB_pos
  have hcancel : C.kB * (∑ i : Fin d, Real.negMulLog (eigenvalues ρ i)) =
      C.kB * Real.log (d : ℝ) ↔
      ∑ i : Fin d, Real.negMulLog (eigenvalues ρ i) = Real.log (d : ℝ) := by
    constructor
    · intro h
      exact mul_left_cancel₀ hkBne h
    · intro h
      rw [h]
  rw [hcancel]
  rw [sum_negMulLog_eq_log_iff hd (eigenvalues ρ) (eigenvalues_nonneg ρ)
    (sum_eigenvalues_eq_one ρ)]
  constructor
  · intro hlam
    let e := Unitary.conjStarAlgAut ℂ (CMatrix d) (eigenvectorUnitary ρ)
    let D : CMatrix d := Matrix.diagonal (RCLike.ofReal ∘ eigenvalues ρ)
    have hspec : ρ.matrix = e D := by
      simpa [e, D, eigenvalues, eigenvectorUnitary] using ρ.isHermitian.spectral_theorem
    have hD : D = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix d) := by
      have hdiag : D = Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
        apply (Matrix.diagonal_eq_diagonal_iff).mpr
        intro i
        simp [D, hlam i]
      rw [hdiag]
      ext i j
      by_cases hij : i = j
      · subst i
        simp [Matrix.one_apply]
      · simp [hij, Matrix.one_apply]
    rw [hspec, hD]
    simp [e, Unitary.conjStarAlgAut_apply, Unitary.coe_mul_star_self]
  · intro hmat
    exact eigenvalues_eq_inv_of_matrix_eq_inv_smul_one ρ hmat


/-! ## Expectation values -/

lemma expectation_star_eq {d : ℕ} (ρ : DensityOperator d) (A : CMatrix d)
    (hA : A.IsHermitian) :
    star (expectation ρ A) = expectation ρ A := by
  unfold expectation
  rw [← Matrix.trace_conjTranspose]
  rw [Matrix.conjTranspose_mul, hA, ρ.isHermitian]
  exact Matrix.trace_mul_comm A ρ.matrix

/-- For a Hermitian observable, `Tr(ρ A)` equals its real part. -/
theorem expectation_eq_ofReal_re {d : ℕ} (ρ : DensityOperator d) (A : CMatrix d)
    (hA : A.IsHermitian) :
    expectation ρ A = ((expectation ρ A).re : ℂ) := by
  apply Complex.ext
  · simp
  · have h := expectation_star_eq ρ A hA
    have him : (expectation ρ A).im = 0 := by
      have := congrArg Complex.im h
      simp at this
      linarith
    simp [him]

/-- The real expectation value of a Hermitian observable is its `re` projection. -/
theorem expectation_eq_ofReal_expectationReal {d : ℕ} (ρ : DensityOperator d)
    (A : CMatrix d) (hA : A.IsHermitian) :
    expectation ρ A = ((expectationReal ρ A : ℝ) : ℂ) := by
  rw [expectation_eq_ofReal_re ρ A hA]
  rfl

/-! ## Unitary conjugation invariance -/

lemma charpoly_unitaryConjugate {d : ℕ} (U : CMatrix d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : DensityOperator d) :
    (unitaryConjugate U hU ρ).matrix.charpoly = ρ.matrix.charpoly := by
  change (U * ρ.matrix * star U).charpoly = ρ.matrix.charpoly
  have hleft : star U * U = 1 := hU.1
  calc
    (U * ρ.matrix * star U).charpoly
        = ((U * ρ.matrix) * star U).charpoly := rfl
    _ = (star U * (U * ρ.matrix)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((star U * U) * ρ.matrix).charpoly := by rw [Matrix.mul_assoc]
    _ = ρ.matrix.charpoly := by rw [hleft, one_mul]

lemma eigenvalues_unitaryConjugate {d : ℕ} (U : CMatrix d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : DensityOperator d) :
    eigenvalues (unitaryConjugate U hU ρ) = eigenvalues ρ := by
  have hiff := Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
    (unitaryConjugate U hU ρ).isHermitian ρ.isHermitian
  have hE : (unitaryConjugate U hU ρ).isHermitian.eigenvalues =
      ρ.isHermitian.eigenvalues := hiff.mpr (charpoly_unitaryConjugate U hU ρ)
  simpa [eigenvalues] using hE

theorem purity_unitaryConjugate {d : ℕ} (U : CMatrix d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : DensityOperator d) :
    purity (unitaryConjugate U hU ρ) = purity ρ := by
  rw [purity_eq_sum_sq_eigenvalues (unitaryConjugate U hU ρ),
    purity_eq_sum_sq_eigenvalues ρ, eigenvalues_unitaryConjugate U hU ρ]

theorem entropy_unitaryConjugate {d : ℕ} (U : CMatrix d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (C : PhysicalConstants)
    (ρ : DensityOperator d) :
    vonNeumannEntropy C (unitaryConjugate U hU ρ) = vonNeumannEntropy C ρ := by
  unfold vonNeumannEntropy
  rw [eigenvalues_unitaryConjugate U hU ρ]

theorem isPure_unitaryConjugate_iff {d : ℕ} (U : CMatrix d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : DensityOperator d) :
    IsPure (unitaryConjugate U hU ρ) ↔ IsPure ρ := by
  have h1 := purity_eq_one_iff_isPure (unitaryConjugate U hU ρ)
  have h2 := purity_eq_one_iff_isPure ρ
  rw [← h1, ← h2, purity_unitaryConjugate U hU ρ]

theorem unitary_conjugation_invariance {d : ℕ} (U : CMatrix d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (C : PhysicalConstants)
    (ρ : DensityOperator d) :
    eigenvalues (unitaryConjugate U hU ρ) = eigenvalues ρ ∧
    purity (unitaryConjugate U hU ρ) = purity ρ ∧
    vonNeumannEntropy C (unitaryConjugate U hU ρ) = vonNeumannEntropy C ρ := by
  exact ⟨eigenvalues_unitaryConjugate U hU ρ,
    purity_unitaryConjugate U hU ρ,
    entropy_unitaryConjugate U hU C ρ⟩

/-! ## Time-independent Hamiltonian evolution -/

lemma evolutionGenerator_star {d : ℕ} (H : Hamiltonian d) (hbar t : ℝ) :
    star (evolutionGenerator H hbar t) = -evolutionGenerator H hbar t := by
  unfold evolutionGenerator
  set c : ℂ := Complex.I * ((-(t / hbar) : ℝ) : ℂ) with hc_def
  have hc : star c = -c := by
    rw [hc_def]
    simp [Complex.star_def, Complex.conj_I]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hc,
    show H.matrixᴴ = H.matrix from H.isHermitian, neg_smul]

lemma evolutionOperator_mem_unitary {d : ℕ} (H : Hamiltonian d) (hbar t : ℝ) :
    evolutionOperator H hbar t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold evolutionOperator
  have hstar : star (evolutionGenerator H hbar t) =
      -evolutionGenerator H hbar t := evolutionGenerator_star H hbar t
  have hstar_exp : star (NormedSpace.exp (evolutionGenerator H hbar t)) =
      NormedSpace.exp (-evolutionGenerator H hbar t) := by
    rw [NormedSpace.star_exp, hstar]
  rw [hstar_exp]
  have hcomm : Commute (evolutionGenerator H hbar t)
      (-evolutionGenerator H hbar t) := (Commute.refl _).neg_right
  rw [← Matrix.exp_add_of_commute (evolutionGenerator H hbar t)
    (-evolutionGenerator H hbar t) hcomm]
  rw [add_neg_cancel, NormedSpace.exp_zero]

/-- Density operator after unitary evolution `ρ(t) = U(t) ρ(0) U(t)†`. -/
def evolutionDensity {d : ℕ} (H : Hamiltonian d) (hbar t : ℝ)
    (ρ : DensityOperator d) : DensityOperator d :=
  unitaryConjugate (evolutionOperator H hbar t)
    (evolutionOperator_mem_unitary H hbar t) ρ

theorem unitary_evolution_invariance {d : ℕ} (C : PhysicalConstants)
    (H : Hamiltonian d) (hbar t : ℝ) (_hhbar : 0 < hbar) (ρ : DensityOperator d) :
    eigenvalues (evolutionDensity H hbar t ρ) = eigenvalues ρ ∧
    purity (evolutionDensity H hbar t ρ) = purity ρ ∧
    vonNeumannEntropy C (evolutionDensity H hbar t ρ) = vonNeumannEntropy C ρ :=
  unitary_conjugation_invariance (evolutionOperator H hbar t)
    (evolutionOperator_mem_unitary H hbar t) C ρ

/-! ## Trace-logarithm form of the von Neumann entropy -/

lemma trace_mul_logDensity_re {d : ℕ} (ρ : DensityOperator d) :
    ((ρ.matrix * logDensity ρ).trace).re =
      ∑ i : Fin d, eigenvalues ρ i * Real.log (eigenvalues ρ i) := by
  let U : CMatrix d := (eigenvectorUnitary ρ : CMatrix d)
  let lam : Fin d → ℝ := eigenvalues ρ
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.log x
  let D : CMatrix d := Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ))
  let L : CMatrix d := Matrix.diagonal (RCLike.ofReal ∘ f ∘ eigenvalues ρ)
  have hspec : ρ.matrix = U * D * star U := spectral_decomposition ρ
  have hlog : logDensity ρ = U * L * star U := by
    unfold logDensity matrixLog
    rw [Matrix.IsHermitian.cfc]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : star U * U = 1 := by
    simpa [U] using Unitary.coe_star_mul_self (eigenvectorUnitary ρ)
  have hprod : ρ.matrix * logDensity ρ =
      U * Matrix.diagonal (fun i => ((lam i * f (lam i) : ℝ) : ℂ)) * star U := by
    calc
      ρ.matrix * logDensity ρ = (U * D * star U) * (U * L * star U) := by
        rw [hspec, hlog]
      _ = U * D * (star U * U) * L * star U := by
        simp only [Matrix.mul_assoc]
      _ = U * D * (1 : CMatrix d) * L * star U := by rw [hUU]
      _ = U * (D * L) * star U := by
        simp only [Matrix.mul_assoc, mul_one]
      _ = U * Matrix.diagonal (fun i => ((lam i * f (lam i) : ℝ) : ℂ)) * star U := by
        congr 2
        change Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ f ∘ eigenvalues ρ) = _
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        change ((lam i : ℝ) : ℂ) * ((f (eigenvalues ρ i) : ℝ) : ℂ) =
          ((lam i * f (lam i) : ℝ) : ℂ)
        change ((lam i : ℝ) : ℂ) * ((f (lam i) : ℝ) : ℂ) =
          ((lam i * f (lam i) : ℝ) : ℂ)
        exact (Complex.ofReal_mul (lam i) (f (lam i))).symm
  rw [hprod, Matrix.trace_mul_cycle]
  rw [hUU, one_mul, Matrix.trace_diagonal]
  have hf : ∀ x : ℝ, f x = Real.log x := by
    intro x
    unfold f
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  have hre : ((∑ i : Fin d, ((lam i * f (lam i) : ℝ) : ℂ))).re =
      ∑ i : Fin d, lam i * Real.log (lam i) := by
    rw [← Complex.ofReal_sum]
    simp [hf]
  exact hre

theorem vonNeumannEntropy_eq_trace_log {d : ℕ} (C : PhysicalConstants)
    (ρ : DensityOperator d) :
    vonNeumannEntropy C ρ =
      -C.kB * ((ρ.matrix * logDensity ρ).trace).re := by
  unfold vonNeumannEntropy
  rw [trace_mul_logDensity_re]
  have hneg : ∑ i : Fin d, Real.negMulLog (eigenvalues ρ i) =
      -∑ i : Fin d, eigenvalues ρ i * Real.log (eigenvalues ρ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.negMulLog_eq_neg]
  rw [hneg]
  ring


/-! ## Bundled main theorem -/

/-- Main finite-dimensional statement for density operators and von Neumann entropy:
spectral decomposition, purity/pure-state criterion, entropy bounds and unique
maximizer, trace-logarithm identity, and invariance under Hamiltonian unitary evolution. -/
theorem main_theorem {d : ℕ} (hd : 0 < d) (C : PhysicalConstants)
    (ρ : DensityOperator d) :
    (∀ i : Fin d, 0 ≤ eigenvalues ρ i) ∧
    (∀ i : Fin d, eigenvalues ρ i ≤ 1) ∧
    (∑ i : Fin d, eigenvalues ρ i = 1) ∧
    (ρ.matrix =
      (eigenvectorUnitary ρ : CMatrix d) *
        Matrix.diagonal (fun i => ((eigenvalues ρ i : ℝ) : ℂ)) *
        star (eigenvectorUnitary ρ : CMatrix d)) ∧
    (IsPure ρ ↔ purity ρ = 1) ∧
    (IsPure ρ ↔ ∃ ψ : CVector d, IsNormalized ψ ∧ ρ.matrix = pureStateMatrix ψ) ∧
    (IsMixed ρ ↔ purity ρ < 1) ∧
    (0 ≤ vonNeumannEntropy C ρ) ∧
    (vonNeumannEntropy C ρ ≤ C.kB * Real.log (d : ℝ)) ∧
    (vonNeumannEntropy C ρ = 0 ↔ IsPure ρ) ∧
    (vonNeumannEntropy C ρ = C.kB * Real.log (d : ℝ) ↔
      ρ.matrix = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix d)) ∧
    (vonNeumannEntropy C ρ = -C.kB * ((ρ.matrix * logDensity ρ).trace).re) ∧
    (∀ (H : Hamiltonian d) (hbar t : ℝ), 0 < hbar →
      eigenvalues (evolutionDensity H hbar t ρ) = eigenvalues ρ ∧
      purity (evolutionDensity H hbar t ρ) = purity ρ ∧
      vonNeumannEntropy C (evolutionDensity H hbar t ρ) =
        vonNeumannEntropy C ρ) := by
  refine ⟨eigenvalues_nonneg ρ, eigenvalue_le_one ρ, sum_eigenvalues_eq_one ρ,
    spectral_decomposition ρ, ?_, ?_, ?_, entropy_nonneg C ρ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (purity_eq_one_iff_isPure ρ).symm
  · exact isPure_iff_exists_normalized_pureState ρ
  · exact isMixed_iff_purity_lt_one ρ
  · exact entropy_le_max hd C ρ
  · exact entropy_eq_zero_iff_pure C ρ
  · exact entropy_eq_max_iff hd C ρ
  · exact vonNeumannEntropy_eq_trace_log C ρ
  · intro H hbar t hhbar
    exact unitary_evolution_invariance C H hbar t hhbar ρ

end

end DMVN
