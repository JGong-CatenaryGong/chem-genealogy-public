/-
Main declaration `ChemRelation.Result`, compatibility boundary / exclusion
lemmas, and concrete non-empty witnesses for the relation between
TH-000209 (FOCK) and TH-000235 (CISEAM).

The proved relation is a **conditional composition** (`conditionalComposition`)
on the explicit candidate space:
two ordered fermionic modes `K = 2` of FOCK, restricted to the one-particle
sector `oneParticleSector` (`FOCK.totalNum` eigenvalue 1), with CISEAM's real
symmetric two-level Hamiltonian coefficients `a(q), b(q), d(q)` realized by the
second-quantized one-body operator `ChemRelation.fockHamiltonian`.

Main conclusions (`ChemRelation.Result`):
1. On `oneParticleSector`, `fockHamiltonian a b d q` acts by `Matrix.mulVec` of
   `CISEAM.hamiltonian a b d q`.
2. Every vector of `oneParticleSector` has `FOCK.totalNum` eigenvalue `1`, and
   `fockHamiltonian` preserves `oneParticleSector`.
3. `adiabaticUpper` and `adiabaticLower` are eigenvalues with nonzero
   eigenvectors inside `oneParticleSector`, and their difference is
   `CISEAM.gap a b d q`.
4. `q` lies in `CISEAM.seam a b d` if and only if the two fermionic levels
   coincide (`adiabaticUpper = adiabaticLower`).
5. If `D ∩ CISEAM.seam = ∅` (with `D` compact and `a, b, d` continuous, via
   `CISEAM.exists_pos_gap_of_seam_disjoint` and `CISEAM.no_path_reaches_seam`),
   the fermionic level splitting has a uniform `ε > 0` lower bound on `D` and no
   confined continuous path `CISEAM.ConfinedPath D` reaches fermionic
   degeneracy.
6. If `D ∩ CISEAM.seam` is nonempty (`CISEAM.exists_zero_gap_of_inter_nonempty`),
   a zero-splitting point exists in `D`.
7. The dichotomy holds for every compact `D` (`CISEAM.seam_accessibility_dichotomy`).

Boundary / exclusion results and witnesses are stated below in this file.

本文件给出 TH-000209（FOCK）与 TH-000235（CISEAM）关系的主声明
`ChemRelation.Result`（条件组合 `conditionalComposition`）、相容性边界与
排除引理（缝相交时不存在一致正劈裂下界；两模 Fock 全空间维数 4 不等于二能级
维数 2；二体相互作用 `U n̂₀ n̂₁` 在桥接单粒子扇区不可见但在双占据态可区分），
以及两个非空具体见证（非简并分支与缝可达零劈裂分支）。
-/

import Definitions
import Proofs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

set_option linter.unusedVariables false

namespace ChemRelation

noncomputable section

/-- Recorded unit/symbol conventions from both artifacts: FOCK occupation
numbers are dimensionless, while CISEAM's `ΔE` carries an energy unit and `Q`
is the nuclear-coordinate symbol.  Energy units enter FOCK operators only
through multiplication of dimensionless `numOp`/`cre`/`ann` combinations by
the real energy coefficients `a, b, d`. -/
theorem convention_units_record :
    FOCK.occupationConvention.symbol = "n_i" ∧
      FOCK.occupationConvention.unit = "1" ∧
      CISEAM.adiabaticGapConvention.symbol = "ΔE" ∧
      CISEAM.nuclearCoordinateConvention.symbol = "Q" :=
  ⟨FOCK.occupationConvention_symbol, rfl, rfl, rfl⟩

/-! ## Primary declaration -/

/-- **Primary declaration (`ChemRelation.Result`).**
Conditional composition of FOCK's two-mode real Fock algebra with CISEAM's
static seam-accessibility theory on the one-particle sector `oneParticleSector`,
under bridge conventions `BP1` (mode/energy-unit dictionary) and explicit sector
restriction `BP2` (one-body one-particle sector).  All sector spectral and seam
identifications (`BP3`) and the compact-domain transfers (`BP4`) are proved. -/
theorem Result
    {Q : Type*} [TopologicalSpace Q]
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (D : Set Q) (hcompact : IsCompact D) :
    (∀ (q : Q) (x y : ℝ),
      fockHamiltonian a b d q (x • state10 + y • state01) =
        ((CISEAM.hamiltonian a b d q).mulVec ![x, y]) 0 • state10 +
          ((CISEAM.hamiltonian a b d q).mulVec ![x, y]) 1 • state01) ∧
    (∀ v ∈ oneParticleSector, FOCK.totalNum v = (1 : ℝ) • v) ∧
    (∀ (q : Q), ∀ v ∈ oneParticleSector,
      fockHamiltonian a b d q v ∈ oneParticleSector) ∧
    (∀ q : Q, ∃ vp vm : FOCK.Fock 2,
      vp ∈ oneParticleSector ∧ vm ∈ oneParticleSector ∧ vp ≠ 0 ∧ vm ≠ 0 ∧
      fockHamiltonian a b d q vp = adiabaticUpper a b d q • vp ∧
      fockHamiltonian a b d q vm = adiabaticLower a b d q • vm ∧
      adiabaticUpper a b d q - adiabaticLower a b d q = CISEAM.gap a b d q) ∧
    (∀ q : Q, q ∈ CISEAM.seam a b d ↔
      adiabaticUpper a b d q = adiabaticLower a b d q) ∧
    (D ∩ CISEAM.seam a b d = ∅ →
      (∃ ε > 0, ∀ q ∈ D,
        ε ≤ adiabaticUpper a b d q - adiabaticLower a b d q) ∧
      (∀ γ : CISEAM.ConfinedPath D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        adiabaticUpper a b d (γ.toFun t) ≠
          adiabaticLower a b d (γ.toFun t))) ∧
    ((D ∩ CISEAM.seam a b d).Nonempty →
      ∃ q ∈ D, adiabaticUpper a b d q = adiabaticLower a b d q) ∧
    ((∃ ε > 0, ∀ q ∈ D,
        ε ≤ adiabaticUpper a b d q - adiabaticLower a b d q) ∨
      (∃ q ∈ D, adiabaticUpper a b d q = adiabaticLower a b d q)) := by
  refine ⟨fun q x y => fockHamiltonian_comb_mulVec a b d q x y,
    fun v hv => totalNum_sector hv,
    fun q v hv => fockHamiltonian_sector_mapsTo a b d q v hv,
    ?_, fun q => (upper_eq_lower_iff_mem_seam a b d q).symm,
    ?_, ?_, ?_⟩
  · intro q
    obtain ⟨vp, vm, hvp, hvm, hvp0, hvm0, hpe, hme⟩ := sector_eigen_pair a b d q
    exact ⟨vp, vm, hvp, hvm, hvp0, hvm0, hpe, hme,
      upper_sub_lower_eq_gap a b d q⟩
  · intro hdisj
    constructor
    · obtain ⟨ε, hε, hle⟩ :=
        CISEAM.exists_pos_gap_of_seam_disjoint a b d ha hb hd hcompact hdisj
      refine ⟨ε, hε, fun q hq => ?_⟩
      rw [upper_sub_lower_eq_gap]
      exact hle q hq
    · intro γ t ht hdeg
      have hnot : γ.toFun t ∉ CISEAM.seam a b d :=
        CISEAM.no_path_reaches_seam a b d hdisj γ t ht
      exact hnot ((upper_eq_lower_iff_mem_seam a b d (γ.toFun t)).mp hdeg)
  · intro hne
    obtain ⟨q, hqD, hgap⟩ :=
      CISEAM.exists_zero_gap_of_inter_nonempty a b d hne
    exact ⟨q, hqD, (upper_eq_lower_iff_gap_zero a b d q).mpr hgap⟩
  · rcases CISEAM.seam_accessibility_dichotomy a b d ha hb hd hcompact with
      hpos | hzero
    · obtain ⟨ε, hε, hle⟩ := hpos
      refine Or.inl ⟨ε, hε, fun q hq => ?_⟩
      rw [upper_sub_lower_eq_gap]
      exact hle q hq
    · obtain ⟨q, hqD, hgap⟩ := hzero
      exact Or.inr ⟨q, hqD, (upper_eq_lower_iff_gap_zero a b d q).mpr hgap⟩

/-! ## Compatibility boundary and exclusion lemmas -/

/-- **Boundary exclusion for the positive-gap branch.**
If `D` meets the CI seam, there is no uniform strictly positive lower bound on
the fermionic level splitting `adiabaticUpper - adiabaticLower` over `D`; hence
`D ∩ CISEAM.seam a b d = ∅` cannot be dropped from the uniform positive-gap
conclusion. -/
theorem no_uniform_pos_splitting_of_seam_inter
    {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) {D : Set Q}
    (hne : (D ∩ CISEAM.seam a b d).Nonempty) :
    ¬ ∃ ε > 0, ∀ q ∈ D,
      ε ≤ adiabaticUpper a b d q - adiabaticLower a b d q := by
  rintro ⟨ε, hε, hle⟩
  obtain ⟨q, hqD, hgap⟩ :=
    CISEAM.exists_zero_gap_of_inter_nonempty a b d hne
  have hsplit : adiabaticUpper a b d q - adiabaticLower a b d q = 0 :=
    (upper_sub_lower_eq_gap a b d q).trans hgap
  have h := hle q hqD
  linarith

/-- **Full-model equivalence exclusion.**
The full two-mode Fock space has real dimension `4 = 2 ^ 2` (via `FOCK.fock_dim`),
not `2`; it admits no linear equivalence with a two-level space `Fin 2 → ℝ`, and
both the vacuum (`totalNum = 0`, `fockOneBody` eigenvalue `0`) and the doubly
occupied state (`totalNum = 2`, `fockOneBody` eigenvalue `a + d`) lie outside the
bridged one-particle sector. -/
theorem full_model_equivalence_excluded (α β γ : ℝ) :
    Module.finrank ℝ (FOCK.Fock 2) = 4 ∧
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      (¬ ∃ _ : FOCK.Fock 2 ≃ₗ[ℝ] (Fin 2 → ℝ), True) ∧
      (FOCK.vacuumVec 2 ∉ oneParticleSector ∧ state11 ∉ oneParticleSector) ∧
      fockOneBody α β γ (FOCK.vacuumVec 2) = 0 ∧
      fockOneBody α β γ state11 = (α + γ) • state11 :=
  ⟨full_fock_finrank_eq_four, two_level_finrank_eq_two,
    no_linearEquiv_full_fock_two_level, extra_sector_not_mem_oneParticleSector,
    fockOneBody_vacuum α β γ, fockOneBody_state11 α β γ⟩

/-- **Observational non-uniqueness of the fermionic lift (two-body blindness).**
For `U ≠ 0`, adding the Hubbard-like two-body term `U • (n̂₀ n̂₁)` to the fermionic
one-body Hamiltonian leaves every vector of `oneParticleSector` and every
one-particle eigenvalue `adiabaticUpper`, `adiabaticLower` unchanged (so all
CISEAM gap/seam/dichotomy conclusions are identical), while changing the energy
of the doubly occupied two-particle state `state11`.  Thus CISEAM's static
gap/seam data cannot distinguish the two fermionic Hamiltonians. -/
theorem interaction_blindness {Q : Type*} [TopologicalSpace Q]
    (U : ℝ) (hU : U ≠ 0) (a b d : Q → ℝ) (q : Q) :
    (∀ v ∈ oneParticleSector,
      interactingFockOneBody U (a q) (b q) (d q) v = fockHamiltonian a b d q v) ∧
    (∃ vp vm : FOCK.Fock 2,
      vp ∈ oneParticleSector ∧ vm ∈ oneParticleSector ∧ vp ≠ 0 ∧ vm ≠ 0 ∧
      interactingFockOneBody U (a q) (b q) (d q) vp =
        adiabaticUpper a b d q • vp ∧
      interactingFockOneBody U (a q) (b q) (d q) vm =
        adiabaticLower a b d q • vm) ∧
    interactingFockOneBody U (a q) (b q) (d q) state11 ≠
      fockHamiltonian a b d q state11 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact interacting_eq_on_sector U (a q) (b q) (d q) hv
  · obtain ⟨vp, vm, hvp, hvm, hvp0, hvm0, hpe, hme⟩ := sector_eigen_pair a b d q
    refine ⟨vp, vm, hvp, hvm, hvp0, hvm0, ?_, ?_⟩
    · rw [interacting_eq_on_sector U (a q) (b q) (d q) hvp]
      exact hpe
    · rw [interacting_eq_on_sector U (a q) (b q) (d q) hvm]
      exact hme
  · exact interacting_differs_off_sector (U := U) (α := a q) (β := b q) (γ := d q) hU

/-! ## Concrete non-empty witnesses -/

namespace Witness

/-! ### Witness 1: non-degenerate compact domain with off-diagonal coupling `b = 2` -/

/-- Diagonal coefficient `a(q) = q + 3` of the positive-gap witness. -/
def posA : ℝ → ℝ := fun q => q + 3

/-- Off-diagonal coupling `b(q) = 2 ≠ 0` of the positive-gap witness. -/
def posB : ℝ → ℝ := fun _ => 2

/-- Second diagonal coefficient `d(q) = q` of the positive-gap witness. -/
def posD : ℝ → ℝ := fun q => q

/-- Compact confined domain `[0, 1]`. -/
def posDomain : Set ℝ := Set.Icc (0 : ℝ) 1

lemma posA_cont : Continuous posA := by
  unfold posA
  exact continuous_id.add continuous_const

lemma posB_cont : Continuous posB := continuous_const

lemma posD_cont : Continuous posD := continuous_id

lemma posDomain_compact : IsCompact posDomain := isCompact_Icc

lemma posDomain_nonempty : (0 : ℝ) ∈ posDomain := by
  simp [posDomain]

/-- The adiabatic gap of the positive-gap witness is constantly `5`
(`sqrt (3² + 4·2²) = sqrt 25 = 5`). -/
lemma pos_gap_eq (q : ℝ) : CISEAM.gap posA posB posD q = 5 := by
  simp only [CISEAM.gap, posA, posB, posD]
  have h : (q + 3 - q) ^ 2 + 4 * (2 : ℝ) ^ 2 = (5 : ℝ) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

lemma pos_seam_empty : CISEAM.seam posA posB posD = ∅ := by
  rw [CISEAM.seam_eq_zeroSet]
  ext q
  simp [pos_gap_eq q]

lemma pos_disj : posDomain ∩ CISEAM.seam posA posB posD = ∅ := by
  rw [pos_seam_empty, Set.inter_empty]

lemma pos_upper_eq (q : ℝ) : adiabaticUpper posA posB posD q = q + 4 := by
  simp only [adiabaticUpper, pos_gap_eq, posA, posD]
  ring

lemma pos_lower_eq (q : ℝ) : adiabaticLower posA posB posD q = q - 1 := by
  simp only [adiabaticLower, pos_gap_eq, posA, posD]
  ring

/-- Non-vacuity check: `Result` applies to the non-degenerate off-diagonal model. -/
theorem witnessPos_Result_instance :
    ∃ ε > 0, ∀ q ∈ posDomain,
      ε ≤ adiabaticUpper posA posB posD q - adiabaticLower posA posB posD q := by
  have hR := Result posA posB posD posA_cont posB_cont posD_cont posDomain
    posDomain_compact
  exact (hR.2.2.2.2.2.1 pos_disj).1

/-- Explicit sharp uniform lower bound `ε = 5` (gap is constantly `5`). -/
lemma pos_explicit_sharp_bound :
    ∃ ε > 0, ∀ q ∈ posDomain,
      ε ≤ adiabaticUpper posA posB posD q - adiabaticLower posA posB posD q := by
  refine ⟨5, by norm_num, fun q _ => ?_⟩
  rw [pos_upper_eq, pos_lower_eq]
  linarith

/-! ### Witness 2: accessible zero-splitting branch on CISEAM's crossing model -/

lemma crossA_cont : Continuous CISEAM.witnessCrossA := by
  unfold CISEAM.witnessCrossA
  exact continuous_id

lemma crossB_cont : Continuous CISEAM.witnessCrossB := by
  unfold CISEAM.witnessCrossB
  exact continuous_id

lemma crossD_cont : Continuous CISEAM.witnessCrossD := by
  unfold CISEAM.witnessCrossD
  exact continuous_const

lemma crossDomain_compact : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc

lemma cross_inter_nonempty :
    (Set.Icc (-1 : ℝ) 1 ∩
      CISEAM.seam CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD).Nonempty := by
  refine ⟨0, ?_, CISEAM.witnessCross_mem_seam⟩
  norm_num

/-- Non-vacuity of `Result`'s accessibility branch on CISEAM's crossing model. -/
theorem witnessCross_Result_instance :
    ∃ q ∈ Set.Icc (-1 : ℝ) 1,
      adiabaticUpper CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD q =
        adiabaticLower CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD q := by
  have hR := Result CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD
    crossA_cont crossB_cont crossD_cont (Set.Icc (-1 : ℝ) 1) crossDomain_compact
  exact hR.2.2.2.2.2.2.1 cross_inter_nonempty

/-- On `[-1, 1]` there is no positive uniform fermionic level splitting,
consistent with and proved via CISEAM's `CISEAM.witnessCross_no_pos_gap_on_Icc`. -/
theorem witness_cross_no_pos_splitting_on_Icc :
    ¬ ∃ ε > 0, ∀ q ∈ Set.Icc (-1 : ℝ) 1,
      ε ≤ adiabaticUpper CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD q -
        adiabaticLower CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD q := by
  rintro ⟨ε, hε, hle⟩
  apply CISEAM.witnessCross_no_pos_gap_on_Icc
  refine ⟨ε, hε, fun q hq => ?_⟩
  rw [← upper_sub_lower_eq_gap]
  exact hle q hq

/-- At the seam point `q = 0` of the crossing model, both fermionic adiabatic
eigenvalues vanish. -/
lemma cross_eigenvalues_zero_at_origin :
    adiabaticUpper CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD 0 = 0 ∧
    adiabaticLower CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD 0 = 0 := by
  constructor <;>
    simp [adiabaticUpper, adiabaticLower, CISEAM.witnessCrossA, CISEAM.witnessCrossD,
      CISEAM.witnessCross_gap_zero]

/-- Two-body interaction blindness witness (`U = 1`, `α = β = γ = 0`): identical
behavior on the entire one-particle sector, different two-particle eigenvalue. -/
theorem interaction_blindness_witness :
    (∀ v ∈ oneParticleSector,
      interactingFockOneBody 1 0 0 0 v = fockOneBody 0 0 0 v) ∧
    interactingFockOneBody 1 0 0 0 state11 = (1 : ℝ) • state11 ∧
    fockOneBody 0 0 0 state11 = (0 : ℝ) • state11 ∧
    interactingFockOneBody 1 0 0 0 state11 ≠ fockOneBody 0 0 0 state11 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    exact interacting_eq_on_sector 1 0 0 0 hv
  · rw [interacting_state11 1 0 0 0]
    norm_num
  · rw [fockOneBody_state11]
    norm_num
  · exact interacting_differs_off_sector (U := 1) (α := 0) (β := 0) (γ := 0) one_ne_zero

/-- **Main non-empty concrete witness for `ChemRelation.Result`.**
On the compact interval `D = [0, 1]` and continuous coefficients `a(q) = q + 3`,
`b(q) = 2` (nonzero off-diagonal hopping), `d(q) = q`:
* `D` is nonempty (`0 ∈ D`) and disjoint from the CI seam;
* fermionic one-particle splitting is identically `5` (sharp lower bound `5`);
* at `q = 0`, the fermionic one-body Hamiltonian has two distinct eigenvalues
  `4` and `-1` on `oneParticleSector`, witnessed by explicit nonzero vectors
  `vp ≠ vm` with `FOCK.totalNum` eigenvalue `1` and eigenvalue equations
  `H(0) vp = 4 • vp`, `H(0) vm = -1 • vm`;
* the full conditional composition `Result` holds for this model (and for every
  other continuous `a, b, d` on compact `D`). -/
theorem witness_Result :
    (0 : ℝ) ∈ posDomain ∧
    posDomain ∩ CISEAM.seam posA posB posD = ∅ ∧
    (∃ ε > 0, ∀ q ∈ posDomain,
      ε ≤ adiabaticUpper posA posB posD q - adiabaticLower posA posB posD q) ∧
    (∀ q : ℝ, adiabaticUpper posA posB posD q - adiabaticLower posA posB posD q = 5) ∧
    (∃ vp vm : FOCK.Fock 2,
      vp ∈ oneParticleSector ∧ vm ∈ oneParticleSector ∧
      vp ≠ 0 ∧ vm ≠ 0 ∧ vp ≠ vm ∧
      FOCK.totalNum vp = (1 : ℝ) • vp ∧
      FOCK.totalNum vm = (1 : ℝ) • vm ∧
      fockHamiltonian posA posB posD 0 vp = (4 : ℝ) • vp ∧
      fockHamiltonian posA posB posD 0 vm = (-1 : ℝ) • vm) ∧
    CISEAM.gap posA posB posD 0 = 5 ∧
    ¬ ∃ _ : FOCK.Fock 2 ≃ₗ[ℝ] (Fin 2 → ℝ), True := by
  have hR := Result posA posB posD posA_cont posB_cont posD_cont posDomain
    posDomain_compact
  refine ⟨posDomain_nonempty, pos_disj, pos_explicit_sharp_bound, ?_, ?_, pos_gap_eq 0,
    no_linearEquiv_full_fock_two_level⟩
  · intro q
    rw [pos_upper_eq, pos_lower_eq]
    ring
  · have h4 : adiabaticUpper posA posB posD 0 = (4 : ℝ) := by
      rw [pos_upper_eq]
      norm_num
    have hm1 : adiabaticLower posA posB posD 0 = (-1 : ℝ) := by
      rw [pos_lower_eq]
      norm_num
    obtain ⟨vp, vm, hvp, hvm, hvp0, hvm0, hpe, hme, _⟩ := hR.2.2.2.1 0
    rw [h4] at hpe
    rw [hm1] at hme
    refine ⟨vp, vm, hvp, hvm, hvp0, hvm0, ?_, totalNum_sector hvp, totalNum_sector hvm,
      hpe, hme⟩
    intro hveq
    have heq : (4 : ℝ) • vp = (-1 : ℝ) • vp := by
      rw [← hpe, hveq, hme]
    have hsub : ((4 : ℝ) - (-1 : ℝ)) • vp = 0 := by
      rw [sub_smul, heq, sub_self]
    have hc : ((4 : ℝ) - (-1 : ℝ)) = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hvp0
    norm_num at hc

end Witness

end

end ChemRelation
