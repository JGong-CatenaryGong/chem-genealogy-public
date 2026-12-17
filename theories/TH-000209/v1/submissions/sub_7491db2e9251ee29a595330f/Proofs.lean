import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Fermionic second quantization and Fock algebra: auxiliary proofs (TH-000209)

Sign lemmas for the fixed-ordering convention, the action of the creation and
annihilation operators on occupation basis states, the resulting two-step
actions, the sign identities behind the canonical anticommutation relations,
and the basis-extension principle used by the main theorems.
-/

namespace FOCK

/-! ### Sign lemmas -/

lemma jwSign_mul_self {K : ℕ} (n : Occ K) (i : Fin K) :
    jwSign n i * jwSign n i = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split_ifs <;> norm_num

/-- Changing a mode `j ≥ i` does not change the sign of mode `i`. -/
lemma jwSign_update_of_le {K : ℕ} (n : Occ K) {i j : Fin K} (h : i ≤ j) (b : Bool) :
    jwSign (Function.update n j b) i = jwSign n i := by
  unfold jwSign
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_filter] at hk
  have hkj : k ≠ j := by
    intro heq
    subst heq
    exact absurd (lt_of_lt_of_le hk.2 h) (lt_irrefl _)
  rw [Function.update_of_ne hkj]

/-- Flipping the occupation of a mode `j < i` reverses the sign of mode `i`. -/
lemma jwSign_update_of_lt {K : ℕ} (n : Occ K) {i j : Fin K} (h : j < i) (b : Bool)
    (hb : b ≠ n j) :
    jwSign (Function.update n j b) i = - jwSign n i := by
  unfold jwSign
  have hj : j ∈ Finset.univ.filter (fun k : Fin K => k < i) := by
    simp [h]
  rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
  have hrest :
      (∏ x ∈ (Finset.univ.filter (fun k : Fin K => k < i)).erase j,
        (if Function.update n j b x = true then (-1 : ℝ) else 1)) =
      (∏ x ∈ (Finset.univ.filter (fun k : Fin K => k < i)).erase j,
        (if n x = true then (-1 : ℝ) else 1)) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Finset.mem_erase] at hx
    rw [Function.update_of_ne hx.1]
  rw [hrest]
  simp only [Function.update_self]
  cases b <;> cases hnj : n j <;> simp_all [neg_mul]

/-! ### Action on occupation basis states -/

lemma ann_basis {K : ℕ} (i : Fin K) (n : Occ K) :
    ann i (fockBasis n) = annBasis i n := by
  simp only [ann, LinearMap.coe_mk, AddHom.coe_mk, fockBasis]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hmn
    have hm : (Pi.single n (1 : ℝ) : Fock K) m = 0 := by simp [hmn]
    simp [hm]
  · intro h
    exact absurd (Finset.mem_univ n) h

lemma cre_basis {K : ℕ} (i : Fin K) (n : Occ K) :
    cre i (fockBasis n) = creBasis i n := by
  simp only [cre, LinearMap.coe_mk, AddHom.coe_mk, fockBasis]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hmn
    have hm : (Pi.single n (1 : ℝ) : Fock K) m = 0 := by simp [hmn]
    simp [hm]
  · intro h
    exact absurd (Finset.mem_univ n) h

lemma ann_annBasis {K : ℕ} (i j : Fin K) (n : Occ K) :
    ann i (annBasis j n) =
      if n j = true then jwSign n j • annBasis i (Function.update n j false) else 0 := by
  rw [annBasis_apply j n]
  by_cases h : n j = true
  · simp [h, map_smul, ann_basis]
  · simp [h, map_zero]

lemma cre_creBasis {K : ℕ} (i j : Fin K) (n : Occ K) :
    cre i (creBasis j n) =
      if n j = false then jwSign n j • creBasis i (Function.update n j true) else 0 := by
  rw [creBasis_apply j n]
  by_cases h : n j = false
  · simp [h, map_smul, cre_basis]
  · simp [h, map_zero]

lemma ann_creBasis {K : ℕ} (i j : Fin K) (n : Occ K) :
    ann i (creBasis j n) =
      if n j = false then jwSign n j • annBasis i (Function.update n j true) else 0 := by
  rw [creBasis_apply j n]
  by_cases h : n j = false
  · simp [h, map_smul, ann_basis]
  · simp [h, map_zero]

lemma cre_annBasis {K : ℕ} (i j : Fin K) (n : Occ K) :
    cre i (annBasis j n) =
      if n j = true then jwSign n j • creBasis i (Function.update n j false) else 0 := by
  rw [annBasis_apply j n]
  by_cases h : n j = true
  · simp [h, map_smul, cre_basis]
  · simp [h, map_zero]

/-- Two linear maps on the Fock space agree when they agree on all occupation
basis states. -/
lemma fock_ext {K : ℕ} {L₁ L₂ : Fock K →ₗ[ℝ] Fock K}
    (h : ∀ n : Occ K, L₁ (fockBasis n) = L₂ (fockBasis n)) : L₁ = L₂ := by
  refine LinearMap.ext fun f => ?_
  have hf : f = ∑ n : Occ K, f n • fockBasis n := by
    simp only [fockBasis]
    have h1 : f = ∑ n : Occ K, Pi.single n (f n) := (Finset.univ_sum_single f).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro n _
    ext m
    simp [Pi.single_apply]
  rw [hf, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul, map_smul, h n]

/-! ### Full two-step actions on distinct modes -/

lemma ann_annBasis_of {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (hi : n i = true) (hj : n j = true) :
    ann i (annBasis j n) =
      (jwSign n j * jwSign (Function.update n j false) i) •
        fockBasis (Function.update (Function.update n j false) i false) := by
  rw [ann_annBasis, if_pos hj, annBasis_apply i (Function.update n j false)]
  have hup : Function.update n j false i = n i := Function.update_of_ne hij false n
  rw [hup, if_pos hi, smul_smul]

lemma ann_annBasis_zero {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (h : ¬(n i = true ∧ n j = true)) : ann i (annBasis j n) = 0 := by
  rw [ann_annBasis]
  by_cases hj : n j = true
  · rw [if_pos hj, annBasis_apply i (Function.update n j false)]
    have hup : Function.update n j false i = n i := Function.update_of_ne hij false n
    rw [hup, if_neg (fun h' => h ⟨h', hj⟩), smul_zero]
  · rw [if_neg hj]

lemma cre_creBasis_of {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (hi : n i = false) (hj : n j = false) :
    cre i (creBasis j n) =
      (jwSign n j * jwSign (Function.update n j true) i) •
        fockBasis (Function.update (Function.update n j true) i true) := by
  rw [cre_creBasis, if_pos hj, creBasis_apply i (Function.update n j true)]
  have hup : Function.update n j true i = n i := Function.update_of_ne hij true n
  rw [hup, if_pos hi, smul_smul]

lemma cre_creBasis_zero {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (h : ¬(n i = false ∧ n j = false)) : cre i (creBasis j n) = 0 := by
  rw [cre_creBasis]
  by_cases hj : n j = false
  · rw [if_pos hj, creBasis_apply i (Function.update n j true)]
    have hup : Function.update n j true i = n i := Function.update_of_ne hij true n
    rw [hup, if_neg (fun h' => h ⟨h', hj⟩), smul_zero]
  · rw [if_neg hj]

lemma ann_creBasis_of {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (hi : n i = true) (hj : n j = false) :
    ann i (creBasis j n) =
      (jwSign n j * jwSign (Function.update n j true) i) •
        fockBasis (Function.update (Function.update n j true) i false) := by
  rw [ann_creBasis, if_pos hj, annBasis_apply i (Function.update n j true)]
  have hup : Function.update n j true i = n i := Function.update_of_ne hij true n
  rw [hup, if_pos hi, smul_smul]

lemma ann_creBasis_zero {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (h : ¬(n i = true ∧ n j = false)) : ann i (creBasis j n) = 0 := by
  rw [ann_creBasis]
  by_cases hj : n j = false
  · rw [if_pos hj, annBasis_apply i (Function.update n j true)]
    have hup : Function.update n j true i = n i := Function.update_of_ne hij true n
    rw [hup, if_neg (fun h' => h ⟨h', hj⟩), smul_zero]
  · rw [if_neg hj]

lemma cre_annBasis_of {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (hi : n i = true) (hj : n j = false) :
    cre j (annBasis i n) =
      (jwSign n i * jwSign (Function.update n i false) j) •
        fockBasis (Function.update (Function.update n i false) j true) := by
  rw [cre_annBasis, if_pos hi, creBasis_apply j (Function.update n i false)]
  have hup : Function.update n i false j = n j := Function.update_of_ne (Ne.symm hij) false n
  rw [hup, if_pos hj, smul_smul]

lemma cre_annBasis_zero {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (h : ¬(n i = true ∧ n j = false)) : cre j (annBasis i n) = 0 := by
  rw [cre_annBasis]
  by_cases hi : n i = true
  · rw [if_pos hi, creBasis_apply j (Function.update n i false)]
    have hup : Function.update n i false j = n j := Function.update_of_ne (Ne.symm hij) false n
    rw [hup, if_neg (fun h' => h ⟨hi, h'⟩), smul_zero]
  · rw [if_neg hi]

/-! ### Sign identities behind the anticommutation relations -/

lemma jwSign_ann_comm {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (hi : n i = true) (hj : n j = true) :
    jwSign n j * jwSign (Function.update n j false) i +
      jwSign n i * jwSign (Function.update n i false) j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [jwSign_update_of_le n (i := i) (j := j) (le_of_lt h) false,
        jwSign_update_of_lt n (i := j) (j := i) h false (by simp [hi])]
    ring
  · rw [jwSign_update_of_lt n (i := i) (j := j) h false (by simp [hj]),
        jwSign_update_of_le n (i := j) (j := i) (le_of_lt h) false]
    ring

lemma jwSign_cre_comm {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (hi : n i = false) (hj : n j = false) :
    jwSign n j * jwSign (Function.update n j true) i +
      jwSign n i * jwSign (Function.update n i true) j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [jwSign_update_of_le n (i := i) (j := j) (le_of_lt h) true,
        jwSign_update_of_lt n (i := j) (j := i) h true (by simp [hi])]
    ring
  · rw [jwSign_update_of_lt n (i := i) (j := j) h true (by simp [hj]),
        jwSign_update_of_le n (i := j) (j := i) (le_of_lt h) true]
    ring

lemma jwSign_mixed_comm {K : ℕ} {i j : Fin K} (hij : i ≠ j) (n : Occ K)
    (hi : n i = true) (hj : n j = false) :
    jwSign n j * jwSign (Function.update n j true) i +
      jwSign n i * jwSign (Function.update n i false) j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [jwSign_update_of_le n (i := i) (j := j) (le_of_lt h) true,
        jwSign_update_of_lt n (i := j) (j := i) h false (by simp [hi])]
    ring
  · rw [jwSign_update_of_lt n (i := i) (j := j) h true (by simp [hj]),
        jwSign_update_of_le n (i := j) (j := i) (le_of_lt h) false]
    ring

/-! ### Concrete two-mode sign data -/

lemma modeSet1 : Finset.univ.filter (fun j : Fin 2 => j < (1 : Fin 2)) = {0} := by decide

lemma modeSet0 : Finset.univ.filter (fun j : Fin 2 => j < (0 : Fin 2)) = ∅ := by decide

lemma update_vacuum_1 : Function.update (vacuum 2) 1 true = occOne1 := by decide

lemma update_vacuum_0 : Function.update (vacuum 2) 0 true = occOne0 := by decide

lemma update_occOne1_0 : Function.update occOne1 0 true = occFull2 := by decide

lemma update_occOne0_1 : Function.update occOne0 1 true = occFull2 := by decide

lemma jwSign_vacuum_1 : jwSign (vacuum 2) 1 = 1 := by
  unfold jwSign
  rw [modeSet1, Finset.prod_singleton]
  simp [vacuum]

lemma jwSign_vacuum_0 : jwSign (vacuum 2) 0 = 1 := by
  unfold jwSign
  rw [modeSet0, Finset.prod_empty]

lemma jwSign_occOne1_0 : jwSign occOne1 0 = 1 := by
  unfold jwSign
  rw [modeSet0, Finset.prod_empty]

lemma jwSign_occOne0_1 : jwSign occOne0 1 = -1 := by
  unfold jwSign
  rw [modeSet1, Finset.prod_singleton]
  simp [occOne0]

end FOCK
