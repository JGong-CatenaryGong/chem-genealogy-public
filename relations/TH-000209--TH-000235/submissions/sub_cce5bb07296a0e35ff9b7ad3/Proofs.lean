/-
Supporting lemmas for the relation between TH-000209 (FOCK) and TH-000235 (CISEAM).

All fermionic operator actions are derived from the accepted left declarations
(`FOCK.numOp_basis`, `FOCK.totalNum_basis`, `FOCK.ann_vacuum`,
`FOCK.ann_unoccupied_vanish`, `FOCK.ann_basis`, `FOCK.cre_annBasis_of`,
`FOCK.cre_annBasis_zero`, `FOCK.fock_dim`), and the seam-accessibility transfers
in `Statements.lean` call the accepted right theorems (`CISEAM.seam_eq_zeroSet`,
`CISEAM.exists_pos_gap_of_seam_disjoint`, `CISEAM.no_path_reaches_seam`,
`CISEAM.exists_zero_gap_of_inter_nonempty`, `CISEAM.seam_accessibility_dichotomy`).

本文件给出桥接的辅助引理：单粒子扇区的张成刻画与粒子数本征值、单体算符在
占据基态上的作用矩阵、上下绝热本征值的非零本征对、劈裂与 `CISEAM.gap` 的等式、
简并与 `CISEAM.seam` 的等价，以及扇区外二体相互作用不可见性与维数排除引理。
-/

import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

set_option linter.unusedVariables false

namespace ChemRelation

noncomputable section

/-! ## Coordinates and nonzeroness of the occupation basis states -/

lemma occOne0_ne_occOne1 : FOCK.occOne0 ≠ FOCK.occOne1 := by decide

lemma state10_at_0 : state10 FOCK.occOne0 = 1 := by
  simp [state10, FOCK.fockBasis]

lemma state10_at_1 : state10 FOCK.occOne1 = 0 := by
  simp [state10, FOCK.fockBasis, occOne0_ne_occOne1]

lemma state01_at_0 : state01 FOCK.occOne0 = 0 := by
  simp [state01, FOCK.fockBasis, Ne.symm occOne0_ne_occOne1]

lemma state01_at_1 : state01 FOCK.occOne1 = 1 := by
  simp [state01, FOCK.fockBasis]

lemma state11_at_full : state11 FOCK.occFull2 = 1 := by
  simp [state11, FOCK.fockBasis]

lemma state10_ne_zero : state10 ≠ 0 := by
  intro h
  have h0 := congrFun h FOCK.occOne0
  rw [state10_at_0] at h0
  simp at h0

lemma state01_ne_zero : state01 ≠ 0 := by
  intro h
  have h0 := congrFun h FOCK.occOne1
  rw [state01_at_1] at h0
  simp at h0

lemma state11_ne_zero : state11 ≠ 0 := by
  intro h
  have h0 := congrFun h FOCK.occFull2
  rw [state11_at_full] at h0
  simp at h0

lemma vacuumVec_ne_zero : FOCK.vacuumVec 2 ≠ 0 := by
  intro h
  have h0 := congrFun h (FOCK.vacuum 2)
  simp [FOCK.vacuumVec, FOCK.fockBasis] at h0

/-! ## One-particle sector membership and total particle number -/

lemma mem_sector_iff (v : FOCK.Fock 2) :
    v ∈ oneParticleSector ↔ ∃ x y : ℝ, v = x • state10 + y • state01 := by
  rw [oneParticleSector, Submodule.mem_span_pair]
  exact ⟨fun ⟨x, y, h⟩ => ⟨x, y, h.symm⟩, fun ⟨x, y, h⟩ => ⟨x, y, h.symm⟩⟩

lemma state10_mem_sector : state10 ∈ oneParticleSector :=
  (mem_sector_iff _).mpr ⟨1, 0, by module⟩

lemma state01_mem_sector : state01 ∈ oneParticleSector :=
  (mem_sector_iff _).mpr ⟨0, 1, by module⟩

lemma totalNum_state10 : FOCK.totalNum state10 = (1 : ℝ) • state10 := by
  rw [state10, FOCK.totalNum_basis]
  simp [FOCK.occOne0]

lemma totalNum_state01 : FOCK.totalNum state01 = (1 : ℝ) • state01 := by
  rw [state01, FOCK.totalNum_basis]
  simp [FOCK.occOne1]

lemma totalNum_sector {v : FOCK.Fock 2} (hv : v ∈ oneParticleSector) :
    FOCK.totalNum v = (1 : ℝ) • v := by
  obtain ⟨x, y, rfl⟩ := (mem_sector_iff v).mp hv
  rw [map_add, map_smul, map_smul, totalNum_state10, totalNum_state01]
  module

lemma totalNum_vacuumVec : FOCK.totalNum (FOCK.vacuumVec 2) = 0 := by
  rw [FOCK.vacuumVec, FOCK.totalNum_basis]
  simp [FOCK.vacuum]

lemma totalNum_state11 : FOCK.totalNum state11 = (2 : ℝ) • state11 := by
  rw [state11, FOCK.totalNum_basis]
  simp [FOCK.occFull2]

/-! ## Single-particle operator actions on basis states -/

lemma numOp_state10_0 : FOCK.numOp 0 state10 = (1 : ℝ) • state10 := by
  rw [state10, FOCK.numOp_basis]
  simp [FOCK.occOne0]

lemma numOp_state10_1 : FOCK.numOp 1 state10 = (0 : ℝ) • state10 := by
  rw [state10, FOCK.numOp_basis]
  simp [FOCK.occOne0]

lemma numOp_state01_0 : FOCK.numOp 0 state01 = (0 : ℝ) • state01 := by
  rw [state01, FOCK.numOp_basis]
  simp [FOCK.occOne1]

lemma numOp_state01_1 : FOCK.numOp 1 state01 = (1 : ℝ) • state01 := by
  rw [state01, FOCK.numOp_basis]
  simp [FOCK.occOne1]

lemma numOp_state11_0 : FOCK.numOp 0 state11 = (1 : ℝ) • state11 := by
  rw [state11, FOCK.numOp_basis]
  simp [FOCK.occFull2]

lemma numOp_state11_1 : FOCK.numOp 1 state11 = (1 : ℝ) • state11 := by
  rw [state11, FOCK.numOp_basis]
  simp [FOCK.occFull2]

lemma numOp_vacuumVec_0 : FOCK.numOp 0 (FOCK.vacuumVec 2) = 0 := by
  rw [FOCK.vacuumVec, FOCK.numOp_basis]
  simp [FOCK.vacuum]

lemma numOp_vacuumVec_1 : FOCK.numOp 1 (FOCK.vacuumVec 2) = 0 := by
  rw [FOCK.vacuumVec, FOCK.numOp_basis]
  simp [FOCK.vacuum]

lemma jwSign_occOne1_1 : FOCK.jwSign FOCK.occOne1 1 = 1 := by
  simp [FOCK.jwSign, FOCK.occOne1]

lemma hop10 : FOCK.cre 1 (FOCK.ann 0 state10) = state01 := by
  rw [state10, FOCK.ann_basis,
    FOCK.cre_annBasis_of (by decide : (0 : Fin 2) ≠ 1) FOCK.occOne0 (by decide) (by decide)]
  have h1 : Function.update FOCK.occOne0 0 false = FOCK.vacuum 2 := by decide
  have h0 : FOCK.jwSign FOCK.occOne0 0 = 1 := by simp [FOCK.jwSign]
  rw [h1, h0, FOCK.jwSign_vacuum_1, FOCK.update_vacuum_1]
  simp

lemma hop01 : FOCK.cre 0 (FOCK.ann 1 state01) = state10 := by
  rw [state01, FOCK.ann_basis,
    FOCK.cre_annBasis_of (by decide : (1 : Fin 2) ≠ 0) FOCK.occOne1 (by decide) (by decide)]
  have h1 : Function.update FOCK.occOne1 1 false = FOCK.vacuum 2 := by decide
  rw [h1, jwSign_occOne1_1, FOCK.jwSign_vacuum_0, FOCK.update_vacuum_0]
  simp

lemma fockOneBody_state10 (α β γ : ℝ) :
    fockOneBody α β γ state10 = α • state10 + β • state01 := by
  simp only [fockOneBody, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [numOp_state10_0, numOp_state10_1,
    FOCK.ann_unoccupied_vanish 1 FOCK.occOne0 (by decide), map_zero, hop10]
  module

lemma fockOneBody_state01 (α β γ : ℝ) :
    fockOneBody α β γ state01 = β • state10 + γ • state01 := by
  simp only [fockOneBody, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [numOp_state01_0, numOp_state01_1,
    FOCK.ann_unoccupied_vanish 0 FOCK.occOne1 (by decide), map_zero, hop01]
  module

lemma fockOneBody_comb (α β γ x y : ℝ) :
    fockOneBody α β γ (x • state10 + y • state01) =
      (α * x + β * y) • state10 + (β * x + γ * y) • state01 := by
  rw [map_add, map_smul, map_smul, fockOneBody_state10, fockOneBody_state01]
  module

lemma smul_comb_eq (c x y : ℝ) :
    c • (x • state10 + y • state01) = (c * x) • state10 + (c * y) • state01 := by
  module

lemma comb_eq_comb {x y x' y' : ℝ} (hx : x = x') (hy : y = y') :
    x • state10 + y • state01 = x' • state10 + y' • state01 := by
  rw [hx, hy]

lemma sector_mapsTo (α β γ : ℝ) :
    ∀ v ∈ oneParticleSector, fockOneBody α β γ v ∈ oneParticleSector := by
  intro v hv
  obtain ⟨x, y, rfl⟩ := (mem_sector_iff v).mp hv
  rw [fockOneBody_comb]
  exact (mem_sector_iff _).mpr ⟨_, _, rfl⟩

lemma fockHamiltonian_sector_mapsTo {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) :
    ∀ v ∈ oneParticleSector, fockHamiltonian a b d q v ∈ oneParticleSector :=
  sector_mapsTo (a q) (b q) (d q)

/-- Matrix identification with `CISEAM.hamiltonian` on vectors of the one-particle sector. -/
lemma fockHamiltonian_comb_mulVec {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) (x y : ℝ) :
    fockHamiltonian a b d q (x • state10 + y • state01) =
      ((CISEAM.hamiltonian a b d q).mulVec ![x, y]) 0 • state10 +
        ((CISEAM.hamiltonian a b d q).mulVec ![x, y]) 1 • state01 := by
  have hmv : (CISEAM.hamiltonian a b d q).mulVec ![x, y] =
      ![(a q) * x + (b q) * y, (b q) * x + (d q) * y] := by
    funext i
    fin_cases i <;>
      simp [CISEAM.hamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [fockHamiltonian, fockOneBody_comb, hmv]
  simp

/-! ## Explicit eigenpairs on the one-particle sector -/

lemma eigen_pair_pure (α β γ : ℝ) :
    ∃ vp vm : FOCK.Fock 2,
      vp ∈ oneParticleSector ∧ vm ∈ oneParticleSector ∧ vp ≠ 0 ∧ vm ≠ 0 ∧
      fockOneBody α β γ vp = ((α + γ + Real.sqrt ((α - γ) ^ 2 + 4 * β ^ 2)) / 2) • vp ∧
      fockOneBody α β γ vm = ((α + γ - Real.sqrt ((α - γ) ^ 2 + 4 * β ^ 2)) / 2) • vm := by
  set s := Real.sqrt ((α - γ) ^ 2 + 4 * β ^ 2) with hs_def
  have hs2 : s ^ 2 = (α - γ) ^ 2 + 4 * β ^ 2 := by
    rw [hs_def]
    exact Real.sq_sqrt (by positivity)
  by_cases hb : β = 0
  · subst hb
    have hs_abs : s = |α - γ| := by
      rw [hs_def, show (α - γ) ^ 2 + 4 * (0 : ℝ) ^ 2 = (α - γ) ^ 2 by ring,
        Real.sqrt_sq_eq_abs]
    rcases le_total α γ with hαγ | hγα
    · have hs' : s = γ - α := by
        rw [hs_abs, abs_of_nonpos (sub_nonpos.mpr hαγ)]
        ring
      have hEp : (α + γ + s) / 2 = γ := by linarith
      have hEm : (α + γ - s) / 2 = α := by linarith
      refine ⟨state01, state10, state01_mem_sector, state10_mem_sector,
        state01_ne_zero, state10_ne_zero, ?_, ?_⟩
      · rw [hEp, fockOneBody_state01]
        module
      · rw [hEm, fockOneBody_state10]
        module
    · have hs' : s = α - γ := by
        rw [hs_abs, abs_of_nonneg (sub_nonneg.mpr hγα)]
      have hEp : (α + γ + s) / 2 = α := by linarith
      have hEm : (α + γ - s) / 2 = γ := by linarith
      refine ⟨state10, state01, state10_mem_sector, state01_mem_sector,
        state10_ne_zero, state01_ne_zero, ?_, ?_⟩
      · rw [hEp, fockOneBody_state10]
        module
      · rw [hEm, fockOneBody_state01]
        module
  · refine ⟨β • state10 + ((α + γ + s) / 2 - α) • state01,
            β • state10 + ((α + γ - s) / 2 - α) • state01, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (mem_sector_iff _).mpr ⟨_, _, rfl⟩
    · exact (mem_sector_iff _).mpr ⟨_, _, rfl⟩
    · intro h
      have h0 := congrFun h FOCK.occOne0
      simp [state10_at_0, state01_at_0] at h0
      exact hb h0
    · intro h
      have h0 := congrFun h FOCK.occOne0
      simp [state10_at_0, state01_at_0] at h0
      exact hb h0
    · rw [fockOneBody_comb, smul_comb_eq]
      have hE : 2 * ((α + γ + s) / 2) = α + γ + s := by ring
      apply comb_eq_comb
      · ring
      · nlinarith [hs2]
    · rw [fockOneBody_comb, smul_comb_eq]
      have hE : 2 * ((α + γ - s) / 2) = α + γ - s := by ring
      apply comb_eq_comb
      · ring
      · nlinarith [hs2]

lemma sector_eigen_pair {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) :
    ∃ vp vm : FOCK.Fock 2,
      vp ∈ oneParticleSector ∧ vm ∈ oneParticleSector ∧ vp ≠ 0 ∧ vm ≠ 0 ∧
      fockHamiltonian a b d q vp = adiabaticUpper a b d q • vp ∧
      fockHamiltonian a b d q vm = adiabaticLower a b d q • vm :=
  eigen_pair_pure (a q) (b q) (d q)

/-! ## Splitting, gap, and seam equivalence -/

lemma upper_sub_lower_eq_gap {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) :
    adiabaticUpper a b d q - adiabaticLower a b d q = CISEAM.gap a b d q := by
  unfold adiabaticUpper adiabaticLower
  ring

lemma upper_eq_lower_iff_gap_zero {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) :
    adiabaticUpper a b d q = adiabaticLower a b d q ↔ CISEAM.gap a b d q = 0 := by
  rw [← sub_eq_zero, upper_sub_lower_eq_gap]

lemma upper_eq_lower_iff_mem_seam {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) :
    adiabaticUpper a b d q = adiabaticLower a b d q ↔ q ∈ CISEAM.seam a b d := by
  rw [upper_eq_lower_iff_gap_zero, CISEAM.seam_eq_zeroSet]
  rfl

/-- On the bridged one-particle sector, the CI seam is exactly the locus where the
fermionic one-particle Hamiltonian acts as a scalar multiple of the identity
(perfect degeneracy of the two single-particle levels). -/
lemma seam_iff_scalar_on_sector {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) :
    q ∈ CISEAM.seam a b d ↔
      ∀ v ∈ oneParticleSector,
        fockHamiltonian a b d q v = ((a q + d q) / 2) • v := by
  constructor
  · intro hq v hv
    have hq' : a q = d q ∧ b q = 0 := by simpa [CISEAM.seam] using hq
    obtain ⟨x, y, rfl⟩ := (mem_sector_iff v).mp hv
    rw [fockHamiltonian, fockOneBody_comb, smul_comb_eq]
    apply comb_eq_comb
    · rw [hq'.1, hq'.2]
      ring
    · rw [hq'.1, hq'.2]
      ring
  · intro h
    have h10 := congrFun (h state10 state10_mem_sector) FOCK.occOne0
    have h11 := congrFun (h state10 state10_mem_sector) FOCK.occOne1
    rw [fockHamiltonian, fockOneBody_state10] at h10 h11
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, state10_at_0, state10_at_1,
      state01_at_0, state01_at_1] at h10 h11
    have had : a q = d q := by linarith
    have hb : b q = 0 := by linarith [h11]
    show a q = d q ∧ b q = 0
    exact ⟨had, hb⟩

/-! ## Extra sectors and full-space dimension mismatch -/

lemma extra_sector_not_mem_oneParticleSector :
    FOCK.vacuumVec 2 ∉ oneParticleSector ∧ state11 ∉ oneParticleSector := by
  constructor
  · intro hv
    have h1 := totalNum_sector hv
    rw [totalNum_vacuumVec] at h1
    have hz : FOCK.vacuumVec 2 = 0 := by
      have := h1.symm
      simpa using this
    exact vacuumVec_ne_zero hz
  · intro hv
    have h1 := totalNum_sector hv
    rw [totalNum_state11] at h1
    have hsub : ((2 : ℝ) - 1) • state11 = 0 := by
      rw [sub_smul, h1, sub_self]
    norm_num at hsub
    exact state11_ne_zero hsub

lemma full_fock_finrank_eq_four : Module.finrank ℝ (FOCK.Fock 2) = 4 := by
  rw [FOCK.fock_dim]
  norm_num

lemma two_level_finrank_eq_two : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
  simp

/-- The full two-mode Fock space cannot be linearly identified with a two-level space. -/
lemma no_linearEquiv_full_fock_two_level :
    ¬ ∃ _ : FOCK.Fock 2 ≃ₗ[ℝ] (Fin 2 → ℝ), True := by
  rintro ⟨e, _⟩
  have h1 : Module.finrank ℝ (FOCK.Fock 2) = Module.finrank ℝ (Fin 2 → ℝ) := e.finrank_eq
  rw [full_fock_finrank_eq_four, two_level_finrank_eq_two] at h1
  norm_num at h1

/-! ## Two-body interaction blindness on the bridged sector -/

lemma twoBodyNum_state10 : twoBodyNum state10 = 0 := by
  simp [twoBodyNum, LinearMap.comp_apply, numOp_state10_1]

lemma twoBodyNum_state01 : twoBodyNum state01 = 0 := by
  simp [twoBodyNum, LinearMap.comp_apply, numOp_state01_1, numOp_state01_0]

lemma twoBodyNum_state11 : twoBodyNum state11 = (1 : ℝ) • state11 := by
  simp only [twoBodyNum, LinearMap.comp_apply]
  rw [numOp_state11_1, map_smul, numOp_state11_0, smul_smul]
  norm_num

lemma twoBodyNum_sector {v : FOCK.Fock 2} (hv : v ∈ oneParticleSector) :
    twoBodyNum v = 0 := by
  obtain ⟨x, y, rfl⟩ := (mem_sector_iff v).mp hv
  rw [map_add, map_smul, map_smul, twoBodyNum_state10, twoBodyNum_state01]
  simp

lemma fockOneBody_state11 (α β γ : ℝ) :
    fockOneBody α β γ state11 = (α + γ) • state11 := by
  have hhop0 : FOCK.cre 0 (FOCK.ann 1 state11) = 0 := by
    rw [state11, FOCK.ann_basis]
    exact FOCK.cre_annBasis_zero (by decide : (1 : Fin 2) ≠ 0) FOCK.occFull2 (by decide)
  have hhop1 : FOCK.cre 1 (FOCK.ann 0 state11) = 0 := by
    rw [state11, FOCK.ann_basis]
    exact FOCK.cre_annBasis_zero (by decide : (0 : Fin 2) ≠ 1) FOCK.occFull2 (by decide)
  simp only [fockOneBody, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [numOp_state11_0, numOp_state11_1, hhop0, hhop1]
  module

lemma fockOneBody_vacuum (α β γ : ℝ) :
    fockOneBody α β γ (FOCK.vacuumVec 2) = 0 := by
  simp only [fockOneBody, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [FOCK.ann_vacuum 1, FOCK.ann_vacuum 0, map_zero, map_zero,
    numOp_vacuumVec_0, numOp_vacuumVec_1]
  simp

lemma interacting_eq_on_sector (U α β γ : ℝ) {v : FOCK.Fock 2}
    (hv : v ∈ oneParticleSector) :
    interactingFockOneBody U α β γ v = fockOneBody α β γ v := by
  simp [interactingFockOneBody, LinearMap.add_apply, LinearMap.smul_apply,
    twoBodyNum_sector hv]

lemma interacting_state11 (U α β γ : ℝ) :
    interactingFockOneBody U α β γ state11 = (α + γ + U) • state11 := by
  rw [interactingFockOneBody, LinearMap.add_apply, LinearMap.smul_apply,
    fockOneBody_state11, twoBodyNum_state11, smul_smul]
  module

lemma interacting_differs_off_sector {U α β γ : ℝ} (hU : U ≠ 0) :
    interactingFockOneBody U α β γ state11 ≠ fockOneBody α β γ state11 := by
  intro hEq
  rw [interacting_state11, fockOneBody_state11] at hEq
  have hsub : ((α + γ + U) - (α + γ)) • state11 = 0 := by
    rw [sub_smul, hEq, sub_self]
  have hU0 : (α + γ + U) - (α + γ) = 0 :=
    (smul_eq_zero.mp hsub).resolve_right state11_ne_zero
  apply hU
  linarith

end

end ChemRelation
