/-
  Auxiliary results and concrete witnesses for TH-000217: Matrix Product State
  Variational Energy Bounds.

  TH-000217 辅助结果与具体见证：显式键分解蕴含 Schmidt 秩界，以及一个二维
  对角 Hamilton 量的非空实例，验证主定理的假设可以满足且结论给出精确的
  变分最小值。
-/
import Statements
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace MPS

lemma hasFactorRank_schmidtRank_le {D : ℕ} {c : BondCut D} {M : ℕ} {ψ : State D}
    (h : c.HasFactorRank M ψ) : c.schmidtRank ψ ≤ M := by
  rcases h with ⟨L, R, hLR⟩
  rw [BondCut.schmidtRank, hLR]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_width L)

/-- Reindexing lemma for sums over a padded bond index. -/
lemma sum_fin_pad {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (f : Fin M₁ → ℂ) :
    (∑ j : Fin M₂, if hj : (j : ℕ) < M₁ then f ⟨(j : ℕ), hj⟩ else 0) =
      ∑ j : Fin M₁, f j := by
  let g : ℕ → ℂ := fun n => if hn : n < M₁ then f ⟨n, hn⟩ else 0
  have hL : (∑ j : Fin M₂, if hj : (j : ℕ) < M₁ then f ⟨(j : ℕ), hj⟩ else 0) =
      ∑ n ∈ Finset.range M₂, g n := by
    rw [Fin.sum_univ_eq_sum_range g M₂]
  have hR : (∑ j : Fin M₁, f j) = ∑ n ∈ Finset.range M₁, g n := by
    rw [← Fin.sum_univ_eq_sum_range g M₁]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g, j.isLt]
  rw [hL, hR]
  have hsub : Finset.range M₁ ⊆ Finset.range M₂ := by
    intro n hn
    simp only [Finset.mem_range] at hn ⊢
    exact lt_of_lt_of_le hn h
  have hsum : (∑ n ∈ Finset.range M₁, g n)
      = ∑ n ∈ Finset.range M₂, g n := by
    refine Finset.sum_subset hsub ?_
    intro n _ hn1
    have hnot : ¬ n < M₁ := by
      intro hlt; exact hn1 (Finset.mem_range.mpr hlt)
    simp [g, hnot]
  exact hsum.symm

/-- Multiplying zero-padded factors recovers the original product. -/
lemma pad_mul_pad {l M₁ M₂ r : ℕ} (h : M₁ ≤ M₂)
    (L : Matrix (Fin l) (Fin M₁) ℂ) (R : Matrix (Fin M₁) (Fin r) ℂ) :
    BondCut.padLeft h L * BondCut.padRight h R = L * R := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hcongr : (∑ j : Fin M₂, BondCut.padLeft h L i j * BondCut.padRight h R j k) =
      ∑ j : Fin M₂, if hj : (j : ℕ) < M₁ then
        (L i ⟨(j : ℕ), hj⟩ * R ⟨(j : ℕ), hj⟩ k) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < M₁ <;>
      simp [BondCut.padLeft, BondCut.padRight, hj]
  rw [hcongr]
  exact sum_fin_pad h (fun j : Fin M₁ => L i j * R j k)

/-- Zero-padding unused Schmidt channels embeds explicit bond-dimension-`M₁`
    factorizations into bond-dimension-`M₂` factorizations. -/
lemma hasFactorRank_mono {D : ℕ} (c : BondCut D) {M₁ M₂ : ℕ} {ψ : State D}
    (h : M₁ ≤ M₂) (hf : c.HasFactorRank M₁ ψ) : c.HasFactorRank M₂ ψ := by
  rcases hf with ⟨L, R, hLR⟩
  refine ⟨BondCut.padLeft h L, BondCut.padRight h R, ?_⟩
  rw [pad_mul_pad h L R]
  exact hLR

/-- Diagonal Hamiltonian expectation formula for a real diagonal matrix. -/
lemma expectation_diagonal {D : ℕ} (d : Fin D → ℝ) (ψ : State D) :
    expectation (Matrix.diagonal (fun i => (d i : ℂ))) ψ =
      ∑ i : Fin D, Complex.normSq (ψ i) * d i := by
  unfold expectation
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq (fun i => (d i : ℂ)) i]
    have hstar : star (ψ i) * ((d i : ℂ) * ψ i) =
        ((d i : ℂ) * (star (ψ i) * ψ i)) := by ring
    rw [show star (ψ i) * (d i : ℂ) * ψ i = star (ψ i) * ((d i : ℂ) * ψ i) by ring]
    rw [hstar]
    rw [Complex.re_ofReal_mul]
    have hns : (star (ψ i) * ψ i).re = Complex.normSq (ψ i) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp
    rw [hns]
    ring
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne (fun i => (d i : ℂ)) (Ne.symm hji)]
    simp
  · simp

/-- The witness diagonal: `(0, 1)` on the two-dimensional basis. -/
def witnessDiag : Fin 2 → ℝ :=
  fun i => if i = ⟨1, by norm_num⟩ then 1 else 0

/-- Concrete two-level system: `H = diag(0,1)` with exact ground state `|0⟩`. -/
noncomputable def witnessSystem : FiniteHamiltonian 2 where
  dim_pos := by norm_num
  H := Matrix.diagonal (fun i : Fin 2 => (witnessDiag i : ℂ))
  H_isHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    rw [isSelfAdjoint_iff]
    funext i
    exact Complex.conj_ofReal (witnessDiag i)
  groundEnergy := 0
  groundState := basisState 2 (by norm_num)
  groundState_normalized := normSq_basisState 2 (by norm_num)
  groundState_expectation := by
    rw [expectation_diagonal witnessDiag]
    simp [basisState, witnessDiag]
  ground_le := by
    intro ψ hψ
    rw [expectation_diagonal witnessDiag]
    refine Finset.sum_nonneg fun i _ => ?_
    have hd : 0 ≤ witnessDiag i := by
      unfold witnessDiag
      split_ifs <;> norm_num
    exact mul_nonneg (Complex.normSq_nonneg (ψ i)) hd
  spectrum := {
    energy := fun n => (n : ℝ)
    ground_le := fun n => by positivity
  }
  spectrum_ground_eq := by simp

/-- The witness ground state is a bond-dimension-1 state with max Schmidt rank ≤ 1. -/
lemma witness_maxSchmidtRank_le {D : ℕ} (G : MPSGeometry D) (hD : 0 < D) :
    G.maxSchmidtRank (basisState D hD) ≤ 1 := by
  unfold MPSGeometry.maxSchmidtRank
  exact Finset.sup_le (fun k _ => schmidtRank_basisState_le_one (G.cuts k) hD)

/-- In the concrete witness system, `E_0 = 0` and the normalized product ground
    state is in every positive-bond-dimension manifold. -/
lemma witness_groundEnergy_le_manifoldEnergy {G : MPSGeometry 2} {M : ℕ}
    (hM : 1 ≤ M) :
    (witnessSystem.groundEnergy ≤ manifoldEnergy witnessSystem G M) :=
  variational_upper_bound witnessSystem G hM

/-- Exact recovery specializes to the witness system for bond dimension 2. -/
lemma witness_exact_recovery (G : MPSGeometry 2) :
    manifoldEnergy witnessSystem G 2 = witnessSystem.groundEnergy := by
  apply exact_recovery_of_maxSchmidtRank_le witnessSystem G
  exact le_trans (witness_maxSchmidtRank_le G (by norm_num)) (by norm_num)

/-- Bond-dimension monotonicity specializes to the witness system. -/
lemma witness_antitone_instance (G : MPSGeometry 2) :
    manifoldEnergy witnessSystem G 2 ≤ manifoldEnergy witnessSystem G 1 :=
  manifoldEnergy_antitone witnessSystem G (by norm_num) (by norm_num)

end MPS
