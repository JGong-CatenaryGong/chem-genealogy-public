/-
  Concrete non-vacuity witnesses for TH-000226: NEVPT2 Dyall-Hamiltonian
  Nonzero-Denominator Condition.

  TH-000226 具体见证：显式单核心/单虚拟轨道 Dyall 模型实例，验证主定理的
  电子亲和势阈值假设非空且分母确实非零；并给出阈值相等时出现零分母入侵态
  的具体见证。
-/
import Statements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

open scoped BigOperators

namespace NEVPT2

/-- If all core orbital energies equal `c`, the minimum magnitude is `|c|`. -/
lemma minCoreMagnitude_eq_of_const {M : DyallModel} {c : ℝ}
    (h : ∀ i, M.epsCore i = c) : M.minCoreMagnitude = |c| := by
  apply le_antisymm
  · have h0 := minCoreMagnitude_le M ⟨0, M.core_nonempty⟩
    rw [h ⟨0, M.core_nonempty⟩] at h0
    exact h0
  · have hmem := minCoreMagnitude_mem M
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have hc : |c| = M.minCoreMagnitude := by
      rw [← hi]
      unfold DyallModel.coreMagnitude
      rw [h i]
    exact le_of_eq hc

/-- Active-space energies for the basic witness model:
    `E_act(m, k) = base(m) + k` with `base 0 = 0`, `base 1 = -1`, `base m≥2 = 0`. -/
def witnessActiveEnergy (m k : ℕ) : ℝ :=
  (if m = 0 then (0 : ℝ) else if m = 1 then -1 else 0) + (k : ℝ)

lemma witnessActiveEnergy_ground_le (m k : ℕ) :
    witnessActiveEnergy m 0 ≤ witnessActiveEnergy m k := by
  unfold witnessActiveEnergy
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simp only [Nat.cast_zero, add_zero]
  linarith

/-- Basic nonempty Dyall model with one core orbital of energy `-2`, one virtual
    orbital of energy `+1`, reference active electron number `0`, and a simple
    active spectrum with `EA_N = 1 < min_i |ε_i| = 2`. -/
noncomputable def witnessModel : DyallModel where
  nCore := 1
  nVirt := 1
  core_nonempty := by norm_num
  epsCore := fun _ => -2
  epsVirt := fun _ => 1
  core_neg := by intro i; norm_num
  virt_pos := by intro a; norm_num
  const := 0
  refActive := 0
  activeEnergy := witnessActiveEnergy
  active_ground_le := witnessActiveEnergy_ground_le
  active_below_le := by
    intro m hm
    have hm0 : m = 0 := by omega
    subst m
    simp [witnessActiveEnergy]
  active_above_le := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    by_cases hm1 : m = 1
    · subst m
      norm_num [witnessActiveEnergy]
    · simp [witnessActiveEnergy, hm0, hm1]

@[simp] lemma witnessModel_nCore : witnessModel.nCore = 1 := rfl
@[simp] lemma witnessModel_nVirt : witnessModel.nVirt = 1 := rfl
@[simp] lemma witnessModel_epsCore (i : Fin witnessModel.nCore) :
    witnessModel.epsCore i = -2 := rfl
@[simp] lemma witnessModel_epsVirt (a : Fin witnessModel.nVirt) :
    witnessModel.epsVirt a = 1 := rfl
@[simp] lemma witnessModel_const : witnessModel.const = 0 := rfl
@[simp] lemma witnessModel_refActive : witnessModel.refActive = 0 := rfl
@[simp] lemma witnessModel_activeEnergy (m k : ℕ) :
    witnessModel.activeEnergy m k = witnessActiveEnergy m k := rfl

/-- Explicit external perturber for `witnessModel`: move one core electron into
    the active space (core occupation `1`, virtual occupation `0`, active `1`). -/
noncomputable def witnessPerturber : witnessModel.Perturber where
  coreOcc := fun _ => (1 : Fin 3)
  virtOcc := fun _ => (0 : Fin 3)
  activeN := 1
  activeLevel := 0
  electron_number := by
    change (∑ i : Fin 1, ((1 : Fin 3).val : ℕ)) +
      (∑ a : Fin 1, ((0 : Fin 3).val : ℕ)) + 1 = 2 * 1 + 0
    norm_num

lemma witnessPerturber_external : witnessPerturber.IsExternal := by
  unfold DyallModel.Perturber.IsExternal
  unfold DyallModel.Perturber.coreHoleCount DyallModel.Perturber.virtCount
  change 0 < (∑ i : Fin 1, (2 - ((1 : Fin 3).val))) +
    (∑ a : Fin 1, ((0 : Fin 3).val))
  norm_num

lemma witness_electronAffinity : witnessModel.electronAffinity = 1 := by
  rw [electronAffinity_eq]
  norm_num [witnessModel, witnessActiveEnergy]

lemma witness_minCoreMagnitude : witnessModel.minCoreMagnitude = 2 := by
  have h : witnessModel.minCoreMagnitude = |(-2 : ℝ)| :=
    minCoreMagnitude_eq_of_const (M := witnessModel) (c := -2) (by intro i; norm_num)
  norm_num at h ⊢
  exact h

lemma witness_ea_lt_minCore :
    witnessModel.electronAffinity < witnessModel.minCoreMagnitude := by
  rw [witness_electronAffinity, witness_minCoreMagnitude]
  norm_num

lemma witness_referenceEnergy : witnessModel.referenceEnergy = -4 := by
  unfold DyallModel.referenceEnergy DyallModel.sectorGroundEnergy
  norm_num [witnessModel, witnessActiveEnergy]

lemma witness_perturberEnergy : witnessPerturber.configEnergy = -3 := by
  unfold DyallModel.Perturber.configEnergy
  change (0 : ℝ) +
    (∑ x : Fin 1, ((1 : Fin 3).val : ℝ) * (-2)) +
    (∑ a : Fin 1, ((0 : Fin 3).val : ℝ) * (1 : ℝ)) +
    witnessActiveEnergy 1 0 = -3
  norm_num [witnessActiveEnergy]

/-- Concrete instance of the main theorem: the witness perturber has nonzero
    denominator `E₀ - E_μ^(0) = -1`. -/
lemma witness_denominator_eq :
    witnessModel.referenceEnergy - witnessPerturber.configEnergy = -1 := by
  rw [witness_referenceEnergy, witness_perturberEnergy]
  norm_num

lemma witness_denominator_ne_zero :
    witnessModel.referenceEnergy - witnessPerturber.configEnergy ≠ 0 :=
  denominator_ne_zero_of_ea_lt_minCore witnessModel witness_ea_lt_minCore
    witnessPerturber witnessPerturber_external

/-- Threshold-sharpness intruder model: identical to `witnessModel` except the
    core energy is `-1`, so `EA_N = min_i |ε_i| = 1` and the strict threshold
    hypothesis fails. -/
noncomputable def thresholdModel : DyallModel :=
  { witnessModel with
    epsCore := fun _ => -1
    core_neg := by intro i; norm_num }

@[simp] lemma thresholdModel_nCore : thresholdModel.nCore = 1 := rfl
@[simp] lemma thresholdModel_nVirt : thresholdModel.nVirt = 1 := rfl
@[simp] lemma thresholdModel_epsCore (i : Fin thresholdModel.nCore) :
    thresholdModel.epsCore i = -1 := rfl
@[simp] lemma thresholdModel_epsVirt (a : Fin thresholdModel.nVirt) :
    thresholdModel.epsVirt a = 1 := rfl
@[simp] lemma thresholdModel_const : thresholdModel.const = 0 := rfl
@[simp] lemma thresholdModel_refActive : thresholdModel.refActive = 0 := rfl
@[simp] lemma thresholdModel_activeEnergy (m k : ℕ) :
    thresholdModel.activeEnergy m k = witnessActiveEnergy m k := rfl

/-- Perturber for `thresholdModel` moving one core electron to the active space. -/
noncomputable def thresholdPerturber : thresholdModel.Perturber where
  coreOcc := fun _ => (1 : Fin 3)
  virtOcc := fun _ => (0 : Fin 3)
  activeN := 1
  activeLevel := 0
  electron_number := by
    change (∑ i : Fin 1, ((1 : Fin 3).val : ℕ)) +
      (∑ a : Fin 1, ((0 : Fin 3).val : ℕ)) + 1 = 2 * 1 + 0
    norm_num

lemma thresholdPerturber_external : thresholdPerturber.IsExternal := by
  unfold DyallModel.Perturber.IsExternal
  unfold DyallModel.Perturber.coreHoleCount DyallModel.Perturber.virtCount
  change 0 < (∑ i : Fin 1, (2 - ((1 : Fin 3).val))) +
    (∑ a : Fin 1, ((0 : Fin 3).val))
  norm_num

lemma threshold_electronAffinity : thresholdModel.electronAffinity = 1 := by
  rw [electronAffinity_eq]
  norm_num [thresholdModel, witnessModel, witnessActiveEnergy]

lemma threshold_minCoreMagnitude : thresholdModel.minCoreMagnitude = 1 := by
  have h : thresholdModel.minCoreMagnitude = |(-1 : ℝ)| :=
    minCoreMagnitude_eq_of_const (M := thresholdModel) (c := -1)
      (by intro i; norm_num)
  norm_num at h ⊢
  exact h

lemma threshold_not_ea_lt :
    ¬ thresholdModel.electronAffinity < thresholdModel.minCoreMagnitude := by
  rw [threshold_electronAffinity, threshold_minCoreMagnitude]
  norm_num

lemma threshold_referenceEnergy : thresholdModel.referenceEnergy = -2 := by
  unfold DyallModel.referenceEnergy DyallModel.sectorGroundEnergy
  norm_num [thresholdModel, witnessModel, witnessActiveEnergy]

lemma threshold_perturberEnergy : thresholdPerturber.configEnergy = -2 := by
  unfold DyallModel.Perturber.configEnergy
  change (0 : ℝ) +
    (∑ x : Fin 1, ((1 : Fin 3).val : ℝ) * (-1)) +
    (∑ a : Fin 1, ((0 : Fin 3).val : ℝ) * (1 : ℝ)) +
    witnessActiveEnergy 1 0 = -2
  norm_num [witnessActiveEnergy]

/-- At `EA_N = min_i |ε_i|` the strict threshold fails and the same external
    excitation has a zero zeroth-order denominator (an intruder state). -/
lemma threshold_intruder_zero_denominator :
    ¬ thresholdModel.electronAffinity < thresholdModel.minCoreMagnitude ∧
      thresholdModel.referenceEnergy - thresholdPerturber.configEnergy = 0 := by
  refine ⟨threshold_not_ea_lt, ?_⟩
  rw [threshold_referenceEnergy, threshold_perturberEnergy]
  norm_num


/-! ### Non-necessity witness

The electron-affinity condition is sufficient but not necessary for nonzero
denominators.  The following model has `EA_N = 2 > min_i |ε_i| = 1` (so the
condition fails), yet every external perturber has a nonzero denominator. -/

/-- Active-space energies for the non-necessity witness:
    `E_act(0,k)=k`, `E_act(1,0)=-2`, `E_act(1,k)=k` for `k≥1`,
    and `E_act(m,k)=k` for `m≥2`. -/
def nonNecessaryActiveEnergy (m k : ℕ) : ℝ :=
  if m = 1 then (if k = 0 then -2 else (k : ℝ)) else (k : ℝ)

lemma nonNecessaryActiveEnergy_ground_le (m k : ℕ) :
    nonNecessaryActiveEnergy m 0 ≤ nonNecessaryActiveEnergy m k := by
  unfold nonNecessaryActiveEnergy
  by_cases hm : m = 1
  · subst m
    by_cases hk : k = 0
    · subst k
      norm_num
    · have hk1 : 1 ≤ k := by omega
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      simp only [hk, ite_false, Nat.cast_zero, ite_true]
      linarith
  · simp [hm]

/-- Non-necessity witness model: `ε_core = -1`, `ε_virt = +1`,
    `refActive = 0`, with `EA_N = 2` and `min_i |ε_i| = 1`. -/
noncomputable def nonNecessaryModel : DyallModel where
  nCore := 1
  nVirt := 1
  core_nonempty := by norm_num
  epsCore := fun _ => -1
  epsVirt := fun _ => 1
  core_neg := by intro i; norm_num
  virt_pos := by intro a; norm_num
  const := 0
  refActive := 0
  activeEnergy := nonNecessaryActiveEnergy
  active_ground_le := nonNecessaryActiveEnergy_ground_le
  active_below_le := by
    intro m hm
    have hm0 : m = 0 := by omega
    subst m
    simp [nonNecessaryActiveEnergy]
  active_above_le := by
    intro m hm
    have hcases : m = 1 ∨ 2 ≤ m := by omega
    rcases hcases with rfl | hm2
    · norm_num [nonNecessaryActiveEnergy]
    · have hmne : m ≠ 1 := by omega
      norm_num [nonNecessaryActiveEnergy, hmne]

@[simp] lemma nonNecessaryModel_nCore : nonNecessaryModel.nCore = 1 := rfl
@[simp] lemma nonNecessaryModel_nVirt : nonNecessaryModel.nVirt = 1 := rfl
@[simp] lemma nonNecessaryModel_epsCore (i : Fin nonNecessaryModel.nCore) :
    nonNecessaryModel.epsCore i = -1 := rfl
@[simp] lemma nonNecessaryModel_epsVirt (a : Fin nonNecessaryModel.nVirt) :
    nonNecessaryModel.epsVirt a = 1 := rfl
@[simp] lemma nonNecessaryModel_const : nonNecessaryModel.const = 0 := rfl
@[simp] lemma nonNecessaryModel_refActive : nonNecessaryModel.refActive = 0 := rfl
@[simp] lemma nonNecessaryModel_activeEnergy (m k : ℕ) :
    nonNecessaryModel.activeEnergy m k = nonNecessaryActiveEnergy m k := rfl

lemma nonNecessary_electronAffinity :
    nonNecessaryModel.electronAffinity = 2 := by
  rw [electronAffinity_eq]
  norm_num [nonNecessaryModel, nonNecessaryActiveEnergy]

lemma nonNecessary_minCoreMagnitude : nonNecessaryModel.minCoreMagnitude = 1 := by
  have h : nonNecessaryModel.minCoreMagnitude = |(-1 : ℝ)| :=
    minCoreMagnitude_eq_of_const (M := nonNecessaryModel) (c := -1)
      (by intro i; norm_num)
  norm_num at h ⊢
  exact h

lemma nonNecessary_not_ea_lt :
    ¬ nonNecessaryModel.electronAffinity < nonNecessaryModel.minCoreMagnitude := by
  rw [nonNecessary_electronAffinity, nonNecessary_minCoreMagnitude]
  norm_num

lemma nonNecessaryActiveEnergy_one_cases (k : ℕ) :
    nonNecessaryActiveEnergy 1 k = -2 ∨
      (1 : ℝ) ≤ nonNecessaryActiveEnergy 1 k := by
  unfold nonNecessaryActiveEnergy
  by_cases hk : k = 0
  · left
    simp [hk]
  · right
    have hk1 : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    simpa [hk] using hkR

lemma nonNecessary_activeEnergy_zero (k : ℕ) :
    nonNecessaryActiveEnergy 0 k = (k : ℝ) := by
  simp [nonNecessaryActiveEnergy]

lemma nonNecessary_activeEnergy_two (k : ℕ) :
    nonNecessaryActiveEnergy 2 k = (k : ℝ) := by
  simp [nonNecessaryActiveEnergy]

/-- Every external perturber of the non-necessity witness has a nonzero
    denominator even though `EA_N < min_i |ε_i|` fails. -/
lemma nonNecessary_all_denominators_nonzero :
    ∀ P : nonNecessaryModel.Perturber, P.IsExternal →
      nonNecessaryModel.referenceEnergy - P.configEnergy ≠ 0 := by
  intro P hExt
  let i0 : Fin nonNecessaryModel.nCore := ⟨0, by simp [nonNecessaryModel]⟩
  let j0 : Fin nonNecessaryModel.nVirt := ⟨0, by simp [nonNecessaryModel]⟩
  have huniv_core : (Finset.univ : Finset (Fin nonNecessaryModel.nCore)) = {i0} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext
    have hx : x.val < 1 := by simpa [nonNecessaryModel] using x.isLt
    have hi : i0.val = 0 := rfl
    omega
  have huniv_virt : (Finset.univ : Finset (Fin nonNecessaryModel.nVirt)) = {j0} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext
    have hx : x.val < 1 := by simpa [nonNecessaryModel] using x.isLt
    have hj : j0.val = 0 := rfl
    omega
  set c : ℕ := (P.coreOcc i0).val
  set v : ℕ := (P.virtOcc j0).val
  set a : ℕ := P.activeN
  set k : ℕ := P.activeLevel
  have hsum_core : (∑ i : Fin nonNecessaryModel.nCore, (P.coreOcc i).val) = c := by
    rw [huniv_core, Finset.sum_singleton]
  have hsum_virt : (∑ x : Fin nonNecessaryModel.nVirt, (P.virtOcc x).val) = v := by
    rw [huniv_virt, Finset.sum_singleton]
  have hsum : c + v + a = 2 := by
    have hcons := P.electron_number
    rw [hsum_core, hsum_virt] at hcons
    simpa [nonNecessaryModel, a] using hcons
  have hExt' : 0 < (2 - c) + v := by
    have hch : P.coreHoleCount = 2 - c := by
      unfold DyallModel.Perturber.coreHoleCount
      rw [huniv_core, Finset.sum_singleton]
    have hvc : P.virtCount = v := by
      unfold DyallModel.Perturber.virtCount
      rw [huniv_virt, Finset.sum_singleton]
    unfold DyallModel.Perturber.IsExternal at hExt
    rw [hch, hvc] at hExt
    exact hExt
  suffices h : P.configEnergy - nonNecessaryModel.referenceEnergy ≠ 0 by
    intro hz
    exact h (by linarith)
  rw [configEnergy_sub_referenceEnergy P]
  have hcore : P.coreHoleEnergy = ((2 - c : ℕ) : ℝ) := by
    unfold DyallModel.Perturber.coreHoleEnergy
    rw [huniv_core]
    simp only [Finset.sum_singleton]
    have heps : |nonNecessaryModel.epsCore i0| = (1 : ℝ) := by
      norm_num [nonNecessaryModel]
    rw [heps, mul_one]
  have hvirt : P.virtEnergy = (v : ℝ) := by
    unfold DyallModel.Perturber.virtEnergy
    rw [huniv_virt]
    simp only [Finset.sum_singleton]
    have heps : nonNecessaryModel.epsVirt j0 = (1 : ℝ) := rfl
    rw [heps, mul_one]
  have hactive : P.activeDifference = nonNecessaryActiveEnergy a k := by
    unfold DyallModel.Perturber.activeDifference
    have hzero : nonNecessaryActiveEnergy 0 0 = 0 := by
      simp [nonNecessaryActiveEnergy]
    change nonNecessaryActiveEnergy a k - nonNecessaryActiveEnergy 0 0 =
      nonNecessaryActiveEnergy a k
    rw [hzero, sub_zero]
  rw [hcore, hvirt, hactive]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha_cases with ha0 | ha1 | ha2
  · -- a = 0
    rw [ha0] at ⊢
    rw [nonNecessary_activeEnergy_zero]
    have hcv_nat : 0 < (2 - c) + v := hExt'
    have hcv_pos : (0 : ℝ) < ((2 - c : ℕ) : ℝ) + (v : ℝ) := by
      rw [← Nat.cast_add]
      exact_mod_cast hcv_nat
    intro hzero
    linarith
  · -- a = 1
    rw [ha1] at ⊢
    have hcv : c + v = 1 := by omega
    have hc_cases : c = 0 ∨ c = 1 := by omega
    rcases hc_cases with hc0 | hc1
    · have hv1 : v = 1 := by omega
      rw [hc0, hv1]
      rcases nonNecessaryActiveEnergy_one_cases k with h | h
      · rw [h]
        norm_num
      · intro hzero
        linarith
    · have hv0 : v = 0 := by omega
      rw [hc1, hv0]
      rcases nonNecessaryActiveEnergy_one_cases k with h | h
      · rw [h]
        norm_num
      · intro hzero
        linarith
  · -- a = 2
    rw [ha2] at ⊢
    have hc0 : c = 0 := by omega
    have hv0 : v = 0 := by omega
    rw [hc0, hv0]
    rw [nonNecessary_activeEnergy_two]
    intro hzero
    norm_num at hzero
    linarith

lemma nonNecessary_condition_not_necessary :
    ¬ nonNecessaryModel.electronAffinity < nonNecessaryModel.minCoreMagnitude ∧
      ∀ P : nonNecessaryModel.Perturber, P.IsExternal →
        nonNecessaryModel.referenceEnergy - P.configEnergy ≠ 0 :=
  ⟨nonNecessary_not_ea_lt, nonNecessary_all_denominators_nonzero⟩

end NEVPT2
