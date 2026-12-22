/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000209
  version: 1
  submission_id: sub_7491db2e9251ee29a595330f
  repo_commit: 035585fa2b106200e60ccfee325bae34ef5a685f
  discipline_version: v2

  Source: accepted formalization of "Fermionic Second Quantization and Fock Algebra".
  Local imports removed and the accepted source files concatenated in dependency
  order so the union compiles as one module.  Declaration names, signatures, and
  proofs are unchanged from task payload source_files.
-/
import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- ===== Definitions.lean ===== -/
/-!
# Fermionic second quantization and Fock algebra: definitions (TH-000209)

Model class: finite-mode fermionic canonical-anticommutation algebra on `K` ordered
single-particle modes.

* `FOCK.Occ K` — occupation patterns `n : Fin K → Bool` (`n_i ∈ {0,1}`);
* `FOCK.Fock K` — the Fock space of real-valued functions on occupation patterns,
  a finite-dimensional real vector space with basis `FOCK.fockBasis`;
* `FOCK.jwSign n i` — the fixed-ordering (Jordan–Wigner) sign of mode `i` in the
  pattern `n`, i.e. `(-1)` raised to the number of occupied modes strictly below `i`;
* `FOCK.ann` / `FOCK.cre` — annihilation and creation operators as linear maps;
* `FOCK.anticomm` — the anticommutator `{A,B} = AB + BA`;
* `FOCK.numOp` / `FOCK.totalNum` — mode and total particle-number operators;
* `FOCK.vacuumVec` — the normalized vacuum state `|0⟩`.
-/

namespace FOCK

/-- Occupation pattern of the `K` ordered fermionic single-particle modes,
with `n i = true` meaning mode `i` is occupied. -/
abbrev Occ (K : ℕ) := Fin K → Bool

/-- The Fock space `ℱ` spanned by the occupation states `|n_1,…,n_K⟩`,
modelled as real-valued functions on occupation patterns. -/
abbrev Fock (K : ℕ) := Occ K → ℝ

/-- The fixed-ordering sign of mode `i` in the pattern `n`: `(-1)` raised to the
number of occupied modes `j < i`. This is the sign convention that makes the
operators obey the canonical anticommutation relations. -/
def jwSign {K : ℕ} (n : Occ K) (i : Fin K) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin K => j < i), (if n j = true then (-1 : ℝ) else 1)

/-- The occupation basis state `|n_1,…,n_K⟩`. -/
def fockBasis {K : ℕ} (n : Occ K) : Fock K := Pi.single n 1

/-- Action of the annihilation operator `a_i` on an occupation basis state. -/
def annBasis {K : ℕ} (i : Fin K) (n : Occ K) : Fock K :=
  if n i = true then jwSign n i • fockBasis (Function.update n i false) else 0

/-- Action of the creation operator `a_i†` on an occupation basis state. -/
def creBasis {K : ℕ} (i : Fin K) (n : Occ K) : Fock K :=
  if n i = false then jwSign n i • fockBasis (Function.update n i true) else 0

lemma annBasis_apply {K : ℕ} (i : Fin K) (n : Occ K) :
    annBasis i n =
      if n i = true then jwSign n i • fockBasis (Function.update n i false) else 0 := rfl

lemma creBasis_apply {K : ℕ} (i : Fin K) (n : Occ K) :
    creBasis i n =
      if n i = false then jwSign n i • fockBasis (Function.update n i true) else 0 := rfl

/-- Annihilation operator `a_i` as a real linear map on the Fock space. -/
def ann {K : ℕ} (i : Fin K) : Fock K →ₗ[ℝ] Fock K where
  toFun f := ∑ n : Occ K, f n • annBasis i n
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, mul_smul]

/-- Creation operator `a_i†` as a real linear map on the Fock space. -/
def cre {K : ℕ} (i : Fin K) : Fock K →ₗ[ℝ] Fock K where
  toFun f := ∑ n : Occ K, f n • creBasis i n
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, mul_smul]

/-- The anticommutator `{A,B} = AB + BA` of two operators on the Fock space. -/
def anticomm {K : ℕ} (A B : Fock K →ₗ[ℝ] Fock K) : Fock K →ₗ[ℝ] Fock K :=
  A.comp B + B.comp A

/-- The vacuum occupation pattern `n_i = 0` for every mode. -/
def vacuum (K : ℕ) : Occ K := fun _ => false

/-- The normalized vacuum state `|0⟩`. -/
def vacuumVec (K : ℕ) : Fock K := fockBasis (vacuum K)

/-- Mode occupation operator `n̂_i = a_i† a_i`. -/
def numOp {K : ℕ} (i : Fin K) : Fock K →ₗ[ℝ] Fock K := (cre i).comp (ann i)

/-- Total particle-number operator `N̂ = ∑_i n̂_i`. -/
def totalNum {K : ℕ} : Fock K →ₗ[ℝ] Fock K := ∑ i : Fin K, numOp i

/-- Shared-kernel quantity convention: mode occupation numbers and all Fock-space
counts in this theory are dimensionless. -/
def occupationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "n_i"
    unit := "1"
    reference := "dimensionless mode occupation number (n_i ∈ {0,1})" }

/-- The recorded convention really is the dimensionless occupation-number
convention. -/
theorem occupationConvention_symbol : occupationConvention.symbol = "n_i" := rfl

/-! ### Concrete two-mode occupation patterns used by the witnesses -/

/-- Two-mode pattern with only mode `1` occupied. -/
def occOne1 : Occ 2 := fun i => decide (i = 1)

/-- Two-mode pattern with only mode `0` occupied. -/
def occOne0 : Occ 2 := fun i => decide (i = 0)

/-- Two-mode pattern with both modes occupied. -/
def occFull2 : Occ 2 := fun _ => true

end FOCK

/- ===== Proofs.lean ===== -/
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

/- ===== Statements.lean ===== -/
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
