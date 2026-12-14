/-
  Main statements and proofs for TH-000226: NEVPT2 Dyall-Hamiltonian
  Nonzero-Denominator Condition.

  TH-000226 主陈述与证明：半正则基下 Dyall 零阶能量的 core/虚拟/活性分解、
  电子亲和势恒等式、活性扇区排序界，以及由
  `EA_N < min_i |ε_i|` 推出每个外部微扰态零阶激发能严格为正、二阶分母
  `E₀ - E_μ^(0)` 非零的主定理。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace NEVPT2

open DyallModel

lemma core_term_diff (M : DyallModel) (i : Fin M.nCore) (n : Fin 3) :
    (n.val : ℝ) * M.epsCore i - 2 * M.epsCore i =
      ((2 - n.val : ℕ) : ℝ) * |M.epsCore i| := by
  have hle : n.val ≤ 2 := Nat.le_of_lt_succ n.isLt
  have hcast : ((2 - n.val : ℕ) : ℝ) = 2 - (n.val : ℝ) := by
    rw [Nat.cast_sub hle]
    norm_num
  rw [hcast]
  have habs : |M.epsCore i| = -M.epsCore i := abs_of_neg (M.core_neg i)
  rw [habs]
  ring

lemma minCoreMagnitude_mem (M : DyallModel) :
    M.minCoreMagnitude ∈ Finset.univ.image M.coreMagnitude := by
  unfold DyallModel.minCoreMagnitude
  exact Finset.min'_mem _ _

lemma minCoreMagnitude_le (M : DyallModel) (i : Fin M.nCore) :
    M.minCoreMagnitude ≤ |M.epsCore i| := by
  unfold DyallModel.minCoreMagnitude
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

lemma minCoreMagnitude_pos (M : DyallModel) : 0 < M.minCoreMagnitude := by
  have hmem := minCoreMagnitude_mem M
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  rw [← hi]
  unfold DyallModel.coreMagnitude
  exact abs_pos.mpr (ne_of_lt (M.core_neg i))

lemma electronAffinity_eq (M : DyallModel) :
    M.electronAffinity =
      M.activeEnergy M.refActive 0 - M.activeEnergy (M.refActive + 1) 0 := by
  unfold DyallModel.electronAffinity DyallModel.groundStateEnergy
    DyallModel.sectorGroundEnergy DyallModel.totalElectrons
  have h1 : 2 * M.nCore + M.refActive - 2 * M.nCore = M.refActive := by omega
  have h2 : 2 * M.nCore + M.refActive + 1 - 2 * M.nCore = M.refActive + 1 := by omega
  rw [h1, h2]
  ring

lemma configEnergy_sub_referenceEnergy {M : DyallModel} (P : M.Perturber) :
    P.configEnergy - M.referenceEnergy =
      P.coreHoleEnergy + P.virtEnergy + P.activeDifference := by
  unfold DyallModel.Perturber.configEnergy DyallModel.referenceEnergy DyallModel.sectorGroundEnergy
    DyallModel.Perturber.coreHoleEnergy DyallModel.Perturber.virtEnergy
    DyallModel.Perturber.activeDifference
  have hcore :
      (∑ i : Fin M.nCore, ((P.coreOcc i).val : ℝ) * M.epsCore i) -
        (∑ i : Fin M.nCore, (2 : ℝ) * M.epsCore i) =
      ∑ i : Fin M.nCore, (((2 - (P.coreOcc i).val : ℕ) : ℝ) * |M.epsCore i|) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact core_term_diff M i (P.coreOcc i)
  have hsplit :
      (M.const + (∑ i : Fin M.nCore, ((P.coreOcc i).val : ℝ) * M.epsCore i)
        + (∑ a : Fin M.nVirt, ((P.virtOcc a).val : ℝ) * M.epsVirt a)
        + M.activeEnergy P.activeN P.activeLevel)
      - (M.const + (∑ i : Fin M.nCore, (2 : ℝ) * M.epsCore i)
        + M.activeEnergy M.refActive 0)
      = ((∑ i : Fin M.nCore, ((P.coreOcc i).val : ℝ) * M.epsCore i) -
          (∑ i : Fin M.nCore, (2 : ℝ) * M.epsCore i))
        + (∑ a : Fin M.nVirt, ((P.virtOcc a).val : ℝ) * M.epsVirt a)
        + (M.activeEnergy P.activeN P.activeLevel - M.activeEnergy M.refActive 0) := by
    ring
  rw [hsplit, hcore]

lemma virtEnergy_nonneg {M : DyallModel} (P : M.Perturber) : 0 ≤ P.virtEnergy := by
  unfold DyallModel.Perturber.virtEnergy
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (M.virt_pos a))

lemma virtEnergy_pos_of_virtCount_pos {M : DyallModel} (P : M.Perturber)
    (hp : 0 < P.virtCount) : 0 < P.virtEnergy := by
  unfold DyallModel.Perturber.virtCount at hp
  have hex : ∃ a ∈ (Finset.univ : Finset (Fin M.nVirt)),
      0 < (P.virtOcc a).val := by
    by_contra h
    have hall : ∀ a : Fin M.nVirt, (P.virtOcc a).val = 0 := by
      intro a
      have hle : ¬ 0 < (P.virtOcc a).val :=
        fun ha => h ⟨a, Finset.mem_univ a, ha⟩
      omega
    have hzero : (∑ a : Fin M.nVirt, (P.virtOcc a).val) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hall a
    omega
  rcases hex with ⟨a, ha, hpos⟩
  unfold DyallModel.Perturber.virtEnergy
  have hnonneg : ∀ b ∈ (Finset.univ : Finset (Fin M.nVirt)),
      0 ≤ ((P.virtOcc b).val : ℝ) * M.epsVirt b := by
    intro b _
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (M.virt_pos b))
  have hposTerm : 0 < ((P.virtOcc a).val : ℝ) * M.epsVirt a :=
    mul_pos (by exact_mod_cast hpos) (M.virt_pos a)
  have hle : ((P.virtOcc a).val : ℝ) * M.epsVirt a ≤
      ∑ b : Fin M.nVirt, ((P.virtOcc b).val : ℝ) * M.epsVirt b := by
    simpa using Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Fin M.nVirt => ((P.virtOcc b).val : ℝ) * M.epsVirt b)
      hnonneg ha
  linarith

lemma coreHoleEnergy_ge {M : DyallModel} (P : M.Perturber) :
    (P.coreHoleCount : ℝ) * M.minCoreMagnitude ≤ P.coreHoleEnergy := by
  unfold DyallModel.Perturber.coreHoleCount DyallModel.Perturber.coreHoleEnergy
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (minCoreMagnitude_le M i) (Nat.cast_nonneg _)

lemma coreHoleCount_eq_zero_iff {M : DyallModel} (P : M.Perturber) :
    P.coreHoleCount = 0 ↔ ∀ i, (P.coreOcc i).val = 2 := by
  constructor
  · intro h i
    have hnot : ¬ ∃ j ∈ (Finset.univ : Finset (Fin M.nCore)),
        0 < 2 - (P.coreOcc j).val := by
      intro hex
      have hpos : 0 < ∑ j : Fin M.nCore, (2 - (P.coreOcc j).val) := by
        simpa using (Finset.sum_pos_iff (s := Finset.univ)
          (f := fun j : Fin M.nCore => 2 - (P.coreOcc j).val)).mpr hex
      unfold DyallModel.Perturber.coreHoleCount at h
      omega
    have hnone : ¬ 0 < 2 - (P.coreOcc i).val :=
      fun hi => hnot ⟨i, Finset.mem_univ i, hi⟩
    have hle : (P.coreOcc i).val ≤ 2 := Nat.le_of_lt_succ (P.coreOcc i).isLt
    omega
  · intro h
    unfold DyallModel.Perturber.coreHoleCount
    apply Finset.sum_eq_zero
    intro i _
    rw [h i]
    norm_num

lemma coreOccupancySum_eq_of_holes_zero {M : DyallModel} (P : M.Perturber)
    (h : P.coreHoleCount = 0) :
    (∑ i : Fin M.nCore, (P.coreOcc i).val) = 2 * M.nCore := by
  have hall := (coreHoleCount_eq_zero_iff P).mp h
  calc
    (∑ i : Fin M.nCore, (P.coreOcc i).val) = ∑ i : Fin M.nCore, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hall i
    _ = 2 * M.nCore := by
      rw [Finset.sum_const]
      simp [Finset.card_univ, Nat.mul_comm]

lemma activeN_le_refActive_of_no_core_holes {M : DyallModel} (P : M.Perturber)
    (hcore : P.coreHoleCount = 0) (hvirt : 0 < P.virtCount) :
    P.activeN ≤ M.refActive := by
  have hcons := P.electron_number
  have hsum := coreOccupancySum_eq_of_holes_zero P hcore
  unfold DyallModel.Perturber.virtCount at hvirt
  rw [hsum] at hcons
  omega

lemma activeDifference_nonneg {M : DyallModel} (P : M.Perturber)
    (h : P.activeN ≤ M.refActive) : 0 ≤ P.activeDifference := by
  unfold DyallModel.Perturber.activeDifference
  have h1 := M.active_below_le P.activeN h
  have h2 := M.active_ground_le P.activeN P.activeLevel
  linarith

lemma activeDifference_ge_neg_ea {M : DyallModel} (P : M.Perturber)
    (h : M.refActive + 1 ≤ P.activeN) :
    -M.electronAffinity ≤ P.activeDifference := by
  unfold DyallModel.Perturber.activeDifference
  have h1 := M.active_above_le P.activeN h
  have h2 := M.active_ground_le P.activeN P.activeLevel
  have hEA := electronAffinity_eq M
  linarith

/-- Under the electron-affinity threshold `EA_N < min_i |ε_i|`, every external
    NEVPT2 perturber has strictly positive zeroth-order excitation energy
    `E_μ^(0) - E₀ > 0`. -/
theorem excitationEnergy_pos_of_ea_lt_minCore (M : DyallModel)
    (hEA : M.electronAffinity < M.minCoreMagnitude)
    (P : M.Perturber) (hExt : P.IsExternal) :
    0 < P.configEnergy - M.referenceEnergy := by
  rw [configEnergy_sub_referenceEnergy P]
  have hminpos : 0 < M.minCoreMagnitude := minCoreMagnitude_pos M
  have hvirt_nn : 0 ≤ P.virtEnergy := virtEnergy_nonneg P
  by_cases hholes : 0 < P.coreHoleCount
  · have hcore_ge := coreHoleEnergy_ge P
    have hhge : (1 : ℝ) ≤ (P.coreHoleCount : ℝ) := by exact_mod_cast hholes
    have hmin_lb : M.minCoreMagnitude ≤
        (P.coreHoleCount : ℝ) * M.minCoreMagnitude := by
      calc
        M.minCoreMagnitude = 1 * M.minCoreMagnitude := by ring
        _ ≤ (P.coreHoleCount : ℝ) * M.minCoreMagnitude :=
          mul_le_mul_of_nonneg_right hhge hminpos.le
    by_cases hact : P.activeN ≤ M.refActive
    · have hact_nn := activeDifference_nonneg P hact
      linarith
    · have hact_ge : M.refActive + 1 ≤ P.activeN := by omega
      have hact_lb := activeDifference_ge_neg_ea P hact_ge
      linarith
  · have hzero : P.coreHoleCount = 0 := by omega
    have hvirtpos : 0 < P.virtCount := by
      unfold DyallModel.Perturber.IsExternal at hExt
      omega
    have hact_le : P.activeN ≤ M.refActive :=
      activeN_le_refActive_of_no_core_holes P hzero hvirtpos
    have hact_nn := activeDifference_nonneg P hact_le
    have hvirt_pos := virtEnergy_pos_of_virtCount_pos P hvirtpos
    have hcore_nn : 0 ≤ P.coreHoleEnergy := by
      have hcore_ge := coreHoleEnergy_ge P
      have hz : (P.coreHoleCount : ℝ) = 0 := by exact_mod_cast hzero
      rw [hz, zero_mul] at hcore_ge
      exact hcore_ge
    linarith

/-- The second-order denominator `E₀ - E_μ^(0)` is nonzero for every external
    perturber when `EA_N < min_i |ε_i|`. -/
theorem denominator_ne_zero_of_ea_lt_minCore (M : DyallModel)
    (hEA : M.electronAffinity < M.minCoreMagnitude)
    (P : M.Perturber) (hExt : P.IsExternal) :
    M.referenceEnergy - P.configEnergy ≠ 0 := by
  have hpos := excitationEnergy_pos_of_ea_lt_minCore M hEA P hExt
  linarith

/-- Equivalent sign statement: the second-order denominator is strictly
    negative under the electron-affinity threshold. -/
theorem denominator_neg_of_ea_lt_minCore (M : DyallModel)
    (hEA : M.electronAffinity < M.minCoreMagnitude)
    (P : M.Perturber) (hExt : P.IsExternal) :
    M.referenceEnergy - P.configEnergy < 0 := by
  have hpos := excitationEnergy_pos_of_ea_lt_minCore M hEA P hExt
  linarith

/-- Main bundled theorem of TH-000226: for a ground-state CASSCF reference in
    the Dyall zeroth-order model with `EA_N < min_i |ε_i|` and `ε_i < 0`, every
    external NEVPT2 perturber has a nonzero second-order denominator and a
    strictly positive excitation energy. -/
theorem nevpt2_nonzero_denominator_condition (M : DyallModel)
    (hEA : M.electronAffinity < M.minCoreMagnitude)
    (P : M.Perturber) (hExt : P.IsExternal) :
    M.referenceEnergy - P.configEnergy ≠ 0 ∧
      0 < P.configEnergy - M.referenceEnergy := by
  have hpos := excitationEnergy_pos_of_ea_lt_minCore M hEA P hExt
  exact ⟨by linarith, hpos⟩

/-- Finite-sum corollary: under `EA_N < min_i |ε_i|`, every denominator in the
    NEVPT2 second-order sum over a finite set of external perturbers is
    nonzero. -/
theorem secondOrderEnergy_denominators_nonzero (M : DyallModel)
    (hEA : M.electronAffinity < M.minCoreMagnitude)
    {ι : Type*} (s : Finset ι) (P : ι → M.Perturber)
    (hExt : ∀ μ ∈ s, (P μ).IsExternal) :
    ∀ μ ∈ s, M.referenceEnergy - (P μ).configEnergy ≠ 0 := by
  intro μ hμ
  exact denominator_ne_zero_of_ea_lt_minCore M hEA (P μ) (hExt μ hμ)

@[simp] lemma nevpt2PerturbationInterface_E2 (E0 E1 E2 : ℝ) :
    (nevpt2PerturbationInterface E0 E1 E2).E2 = E2 := rfl

end NEVPT2
