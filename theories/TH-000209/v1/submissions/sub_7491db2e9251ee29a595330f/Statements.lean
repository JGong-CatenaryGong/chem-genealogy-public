import Definitions
import Proofs

/-!
# Fermionic second quantization and Fock algebra: main statements (TH-000209)

The canonical anticommutation relations, the nilpotency of the mode operators,
annihilation of the vacuum, the occupation-number eigenvalues, exclusion and the
exchange sign, the dimension of the Fock space, and the spanning property of the
antisymmetric Fock basis.

Primary declaration: `FOCK.main_theorem`.
-/

namespace FOCK

/-! ### Canonical anticommutation relations -/

/-- `{a_i, a_j} = 0`. -/
theorem ann_anticomm {K : ℕ} (i j : Fin K) :
    (ann i).comp (ann j) + (ann j).comp (ann i) = 0 := by
  apply fock_ext
  intro n
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ann_basis, ann_basis, LinearMap.zero_apply]
  by_cases hij : i = j
  · subst hij
    rw [ann_annBasis]
    by_cases h : n i = true
    · rw [if_pos h, annBasis_apply i (Function.update n i false), Function.update_self]
      simp
    · rw [if_neg h, add_zero]
  · by_cases h : n i = true ∧ n j = true
    · rw [ann_annBasis_of hij n h.1 h.2, ann_annBasis_of (Ne.symm hij) n h.2 h.1]
      have hst : Function.update (Function.update n i false) j false =
          Function.update (Function.update n j false) i false :=
        Function.update_comm hij false false n
      rw [hst, ← add_smul, jwSign_ann_comm hij n h.1 h.2, zero_smul]
    · rw [ann_annBasis_zero hij n h,
          ann_annBasis_zero (Ne.symm hij) n (fun ⟨a, b⟩ => h ⟨b, a⟩), add_zero]

/-- `{a_i†, a_j†} = 0`. -/
theorem cre_anticomm {K : ℕ} (i j : Fin K) :
    (cre i).comp (cre j) + (cre j).comp (cre i) = 0 := by
  apply fock_ext
  intro n
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      cre_basis, cre_basis, LinearMap.zero_apply]
  by_cases hij : i = j
  · subst hij
    rw [cre_creBasis]
    by_cases h : n i = false
    · rw [if_pos h, creBasis_apply i (Function.update n i true), Function.update_self]
      simp
    · rw [if_neg h, add_zero]
  · by_cases h : n i = false ∧ n j = false
    · rw [cre_creBasis_of hij n h.1 h.2, cre_creBasis_of (Ne.symm hij) n h.2 h.1]
      have hst : Function.update (Function.update n i true) j true =
          Function.update (Function.update n j true) i true :=
        Function.update_comm hij true true n
      rw [hst, ← add_smul, jwSign_cre_comm hij n h.1 h.2, zero_smul]
    · rw [cre_creBasis_zero hij n h,
          cre_creBasis_zero (Ne.symm hij) n (fun ⟨a, b⟩ => h ⟨b, a⟩), add_zero]

/-- `{a_i, a_j†} = δ_ij I`. -/
theorem ann_cre_anticomm {K : ℕ} (i j : Fin K) :
    (ann i).comp (cre j) + (cre j).comp (ann i) = if i = j then 1 else 0 := by
  apply fock_ext
  intro n
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ann_basis, cre_basis]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    change ann i (creBasis i n) + cre i (annBasis i n) = fockBasis n
    have h1 : ann i (creBasis i n) =
        if n i = false then
          jwSign n i • (jwSign n i • fockBasis (Function.update n i false)) else 0 := by
      rw [ann_creBasis]
      by_cases h : n i = false
      · rw [if_pos h, annBasis_apply i (Function.update n i true), Function.update_self,
            jwSign_update_of_le n (le_refl i) true, Function.update_idem, if_pos rfl, if_pos h]
      · rw [if_neg h, if_neg h]
    have h2 : cre i (annBasis i n) =
        if n i = true then
          jwSign n i • (jwSign n i • fockBasis (Function.update n i true)) else 0 := by
      rw [cre_annBasis]
      by_cases h : n i = true
      · rw [if_pos h, creBasis_apply i (Function.update n i false), Function.update_self,
            jwSign_update_of_le n (le_refl i) false, Function.update_idem, if_pos rfl, if_pos h]
      · rw [if_neg h, if_neg h]
    rw [h1, h2]
    by_cases h : n i = true
    · have hup : Function.update n i true = n := by
        rw [← h]
        exact Function.update_eq_self i n
      rw [if_neg (by simp [h]), if_pos h, zero_add, smul_smul, jwSign_mul_self, one_smul, hup]
    · have h' : n i = false := by cases hn : n i <;> simp_all
      have hup : Function.update n i false = n := by
        rw [← h']
        exact Function.update_eq_self i n
      rw [if_pos h', if_neg h, add_zero, smul_smul, jwSign_mul_self, one_smul, hup]
  · rw [if_neg hij, LinearMap.zero_apply]
    by_cases h : n i = true ∧ n j = false
    · rw [ann_creBasis_of hij n h.1 h.2, cre_annBasis_of hij n h.1 h.2]
      have hst : Function.update (Function.update n i false) j true =
          Function.update (Function.update n j true) i false :=
        Function.update_comm hij false true n
      rw [hst, ← add_smul, jwSign_mixed_comm hij n h.1 h.2, zero_smul]
    · rw [ann_creBasis_zero hij n h, cre_annBasis_zero hij n h, add_zero]

/-- CAR in anticommutator notation: `{a_i, a_j} = 0`. -/
theorem car_ann_ann {K : ℕ} (i j : Fin K) : anticomm (ann i) (ann j) = 0 := by
  unfold anticomm
  exact ann_anticomm i j

/-- CAR in anticommutator notation: `{a_i†, a_j†} = 0`. -/
theorem car_cre_cre {K : ℕ} (i j : Fin K) : anticomm (cre i) (cre j) = 0 := by
  unfold anticomm
  exact cre_anticomm i j

/-- CAR in anticommutator notation: `{a_i, a_j†} = δ_ij I`. -/
theorem car_ann_cre {K : ℕ} (i j : Fin K) :
    anticomm (ann i) (cre j) = if i = j then 1 else 0 := by
  unfold anticomm
  exact ann_cre_anticomm i j

/-! ### Nilpotency and the vacuum -/

/-- `a_i² = 0`. -/
theorem ann_sq {K : ℕ} (i : Fin K) : (ann i).comp (ann i) = 0 := by
  have h : (2 : ℝ) • ((ann i).comp (ann i)) = 0 := by
    rw [two_smul]
    exact ann_anticomm i i
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- `(a_i†)² = 0`. -/
theorem cre_sq {K : ℕ} (i : Fin K) : (cre i).comp (cre i) = 0 := by
  have h : (2 : ℝ) • ((cre i).comp (cre i)) = 0 := by
    rw [two_smul]
    exact cre_anticomm i i
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- `a_i |0⟩ = 0`. -/
theorem ann_vacuum {K : ℕ} (i : Fin K) : ann i (vacuumVec K) = 0 := by
  rw [vacuumVec, ann_basis, annBasis_apply]
  simp [vacuum]

/-- The vacuum state is normalized: `∑_n ⟨0|n⟩² = 1`. -/
theorem vacuum_normalized (K : ℕ) :
    ∑ n : Occ K, vacuumVec K n * vacuumVec K n = 1 := by
  simp only [vacuumVec, fockBasis]
  rw [Finset.sum_eq_single (vacuum K)]
  · simp
  · intro m _ hm
    simp [Pi.single_apply, hm]
  · intro h
    exact absurd (Finset.mem_univ (vacuum K)) h

/-! ### Occupation-number operators -/

/-- `n̂_i = a_i† a_i` has eigenvalue `n_i` on the basis state `|n⟩`. -/
theorem numOp_basis {K : ℕ} (i : Fin K) (n : Occ K) :
    numOp i (fockBasis n) = (if n i = true then (1 : ℝ) else 0) • fockBasis n := by
  rw [numOp, LinearMap.comp_apply, ann_basis, cre_annBasis]
  by_cases h : n i = true
  · rw [if_pos h, creBasis_apply i (Function.update n i false), Function.update_self,
        jwSign_update_of_le n (le_refl i) false, Function.update_idem]
    have hup : Function.update n i true = n := by
      rw [← h]
      exact Function.update_eq_self i n
    simp [smul_smul, jwSign_mul_self, hup, h]
  · rw [if_neg h, if_neg h, zero_smul]

/-- `N̂ = ∑_i n̂_i` has eigenvalue `∑_i n_i` on the basis state `|n⟩`. -/
theorem totalNum_basis {K : ℕ} (n : Occ K) :
    totalNum (fockBasis n) =
      (∑ i : Fin K, if n i = true then (1 : ℝ) else 0) • fockBasis n := by
  simp only [totalNum, LinearMap.sum_apply, numOp_basis, ← Finset.sum_smul]

/-! ### Exclusion and the exchange sign -/

/-- Applying a creation operator to an already occupied mode annihilates the state. -/
theorem cre_occupied_vanish {K : ℕ} (i : Fin K) (n : Occ K) (h : n i = true) :
    cre i (fockBasis n) = 0 := by
  rw [cre_basis, creBasis_apply, if_neg (by simp [h])]

/-- Applying an annihilation operator to an unoccupied mode annihilates the state. -/
theorem ann_unoccupied_vanish {K : ℕ} (i : Fin K) (n : Occ K) (h : n i = false) :
    ann i (fockBasis n) = 0 := by
  rw [ann_basis, annBasis_apply, if_neg (by simp [h])]

/-- Exchanging the order of two creation operators introduces a minus sign. -/
theorem cre_exchange_sign {K : ℕ} (i j : Fin K) :
    (cre i).comp (cre j) = -((cre j).comp (cre i)) :=
  eq_neg_of_add_eq_zero_left (cre_anticomm i j)

/-- Exchanging the order of two annihilation operators introduces a minus sign. -/
theorem ann_exchange_sign {K : ℕ} (i j : Fin K) :
    (ann i).comp (ann j) = -((ann j).comp (ann i)) :=
  eq_neg_of_add_eq_zero_left (ann_anticomm i j)

/-! ### Generation of the antisymmetric Fock basis and its dimension -/

/-- A creation operator maps an occupation basis state with unoccupied mode `i`
to the basis state with mode `i` occupied, up to the fixed-ordering sign. -/
theorem cre_maps_basis {K : ℕ} (i : Fin K) (n : Occ K) (h : n i = false) :
    cre i (fockBasis n) = jwSign n i • fockBasis (Function.update n i true) := by
  rw [cre_basis, creBasis_apply, if_pos h]

/-- An annihilation operator maps an occupation basis state with occupied mode `i`
to the basis state with mode `i` unoccupied, up to the fixed-ordering sign. -/
theorem ann_maps_basis {K : ℕ} (i : Fin K) (n : Occ K) (h : n i = true) :
    ann i (fockBasis n) = jwSign n i • fockBasis (Function.update n i false) := by
  rw [ann_basis, annBasis_apply, if_pos h]

/-- The occupation patterns of `K` modes are `2^K` in number. -/
theorem occ_card (K : ℕ) : Fintype.card (Occ K) = 2 ^ K := by
  simp [Occ, Fintype.card_fun]

/-- `dim ℱ = 2^K`. -/
theorem fock_dim (K : ℕ) : Module.finrank ℝ (Fock K) = 2 ^ K := by
  rw [Module.finrank_pi_fintype]
  simp [Fintype.card_fun]

/-- The occupation basis states span the whole Fock space. -/
theorem fockBasis_span (K : ℕ) :
    Submodule.span ℝ (Set.range (fockBasis (K := K))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ n : Occ K, f n • fockBasis n := by
    simp only [fockBasis]
    have h1 : f = ∑ n : Occ K, Pi.single n (f n) := (Finset.univ_sum_single f).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro n _
    ext m
    simp [Pi.single_apply]
  rw [hf]
  exact Submodule.sum_mem _ fun n _ =>
    Submodule.smul_mem _ (f n) (Submodule.subset_span ⟨n, rfl⟩)

/-! ### Concrete nontriviality witnesses -/

/-- Same-mode anticommutator acts as the identity on every two-mode basis state. -/
theorem witness_ann_cre_same (n : Occ 2) :
    ann 0 (cre 0 (fockBasis n)) + cre 0 (ann 0 (fockBasis n)) = fockBasis n := by
  have h := congrArg (fun L => L (fockBasis n)) (ann_cre_anticomm (K := 2) 0 0)
  simpa using h

/-- Distinct-mode anticommutator vanishes on every two-mode basis state. -/
theorem witness_ann_cre_distinct (n : Occ 2) :
    ann 0 (cre 1 (fockBasis n)) + cre 1 (ann 0 (fockBasis n)) = 0 := by
  have h := congrArg (fun L => L (fockBasis n)) (ann_cre_anticomm (K := 2) 0 1)
  simpa using h

/-- Creating mode `1` first and mode `0` second on the vacuum gives the
two-particle state with a plus sign. -/
theorem witness_cre_order_plus :
    cre 0 (cre 1 (vacuumVec 2)) = fockBasis occFull2 := by
  rw [vacuumVec, cre_basis, creBasis_apply, if_pos (by decide : (vacuum 2) 1 = false),
      jwSign_vacuum_1, one_smul, update_vacuum_1, cre_basis, creBasis_apply,
      if_pos (by decide : occOne1 0 = false), jwSign_occOne1_0, one_smul,
      update_occOne1_0]

/-- Creating mode `0` first and mode `1` second on the vacuum gives the
two-particle state with a minus sign: exchanging the order of two distinct
creation operators introduces a minus sign. -/
theorem witness_cre_order_minus :
    cre 1 (cre 0 (vacuumVec 2)) = - fockBasis occFull2 := by
  rw [vacuumVec, cre_basis, creBasis_apply, if_pos (by decide : (vacuum 2) 0 = false),
      jwSign_vacuum_0, one_smul, update_vacuum_0, cre_basis, creBasis_apply,
      if_pos (by decide : occOne0 1 = false), jwSign_occOne0_1, update_occOne0_1,
      neg_one_smul]

/-- Exclusion on a concrete two-mode state: mode `0` is already occupied. -/
theorem witness_exclusion : cre 0 (fockBasis occOne0) = 0 := by
  refine cre_occupied_vanish 0 occOne0 ?_
  decide

/-- Annihilation of the two-mode vacuum. -/
theorem witness_vacuum_annihilated (i : Fin 2) : ann i (vacuumVec 2) = 0 :=
  ann_vacuum i

/-! ### Main bundle -/

/-- Main declaration of the theory card: the canonical anticommutation relations,
nilpotency of the mode operators, annihilation of the vacuum, the occupation and
total particle-number eigenvalues, and the dimension of the Fock space. -/
theorem main_theorem (K : ℕ) (i j : Fin K) (n : Occ K) :
    anticomm (ann i) (ann j) = 0 ∧
    anticomm (cre i) (cre j) = 0 ∧
    anticomm (ann i) (cre j) = (if i = j then 1 else 0) ∧
    (ann i).comp (ann i) = 0 ∧
    (cre i).comp (cre i) = 0 ∧
    ann i (vacuumVec K) = 0 ∧
    numOp i (fockBasis n) = (if n i = true then (1 : ℝ) else 0) • fockBasis n ∧
    totalNum (fockBasis n) =
      (∑ k : Fin K, if n k = true then (1 : ℝ) else 0) • fockBasis n ∧
    Module.finrank ℝ (Fock K) = 2 ^ K := by
  refine ⟨car_ann_ann i j, car_cre_cre i j, car_ann_cre i j, ann_sq i, cre_sq i,
    ann_vacuum i, numOp_basis i n, totalNum_basis n, fock_dim K⟩

end FOCK
