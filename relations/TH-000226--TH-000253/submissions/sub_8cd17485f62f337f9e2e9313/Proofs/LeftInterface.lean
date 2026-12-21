/-
Interface copy — LEFT theory (read-only).

Source: TH-000226 "NEVPT2 Dyall-Hamiltonian Nonzero-Denominator Condition"
theory_version = 1, submission_id = sub_3da7cc16e7e1ea8c74798cb9,
repo_commit = 0b590a5c784d98e70c10d1938064d650b780edb5,
repo_path = theories/TH-000226/v1/submissions/sub_3da7cc16e7e1ea8c74798cb9.

Verbatim concatenation of the accepted artifact's `Definitions.lean`,
`Statements.lean` and `Proofs/Witness.lean` (in dependency order); only the
local `import` lines were hoisted to the top and the trivial `Proofs.lean`
import umbrella was skipped. No declaration name or signature is changed and
no proof is edited.
-/

import ChemLean.Kernel.Spectral
import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-! ## Source file: `Definitions.lean` -/
/-
  Definitions for TH-000226: NEVPT2 Dyall-Hamiltonian Nonzero-Denominator Condition.

  TH-000226 定义层：半正则轨道下的 core/虚拟轨道能、保留完整活性空间双电子
  Hamilton 量的 Dyall 零阶能谱接口、中性体系电子亲和势、外部微扰组态与二阶
  NEVPT2 能量求和。量纲/单位约定复用 `ChemLean.Kernel.Units`，微扰能量记录
  复用 `ChemLean.Kernel.PerturbationInterface`。
-/

open scoped BigOperators

namespace NEVPT2

/-- Shared convention for NEVPT2 zeroth-order and second-order energies.
    Energies are real numbers in a coherent energy unit (Hartree in atomic units,
    or coherent SI joule under the kernel `SIUnit.joule` rescaling); the additive
    scalar constant of the Dyall Hamiltonian cancels in every energy difference. -/
def nevpt2Convention : ChemLean.Kernel.QuantityConvention where
  symbol := "E^(0), E^(2)"
  unit := "Hartree (atomic units) or coherent SI energy units"
  reference := "ground-state CASSCF reference Ψ₀ with E₀ = ⟨Ψ₀|H^(0)|Ψ₀⟩"

/-- Energy unit used in the formal model: the kernel coherent-SI joule.
    Atomic units differ only by a fixed positive rescaling and cancel from the
    denominator-nonzero condition. -/
def nevpt2EnergyUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.energy :=
  ChemLean.Kernel.SIUnit.joule

/-- Data of a ground-state CASSCF reference partitioned by the Dyall zeroth-order
    Hamiltonian in a semicanonical orbital basis.

    * `epsCore i < 0`: core orbital energies in the semicanonical basis.
    * `epsVirt a > 0`: virtual orbital energies in the semicanonical basis.
    * `activeEnergy m k`: the complete active-space two-electron Hamiltonian
      spectrum; `k` is a level index and `m` the active electron number. The
      field `active_ground_le` records that level `0` is the sector ground state.
    * `active_below_le`: the reference active sector `refActive` is not above
      sectors with fewer active electrons (nonnegative ionization thresholds).
    * `active_above_le`: the first electron-attached active sector `refActive + 1`
      is not above any higher attachment sector (higher electron attachments do
      not lower the ground-state energy below the single attachment).
    * `const` is the scalar constant entering the Dyall Hamiltonian. -/
structure DyallModel where
  nCore : ℕ
  nVirt : ℕ
  core_nonempty : 0 < nCore
  epsCore : Fin nCore → ℝ
  epsVirt : Fin nVirt → ℝ
  core_neg : ∀ i, epsCore i < 0
  virt_pos : ∀ a, 0 < epsVirt a
  const : ℝ
  refActive : ℕ
  activeEnergy : ℕ → ℕ → ℝ
  active_ground_le : ∀ m k, activeEnergy m 0 ≤ activeEnergy m k
  active_below_le : ∀ m, m ≤ refActive → activeEnergy refActive 0 ≤ activeEnergy m 0
  active_above_le : ∀ m, refActive + 1 ≤ m →
    activeEnergy (refActive + 1) 0 ≤ activeEnergy m 0

namespace DyallModel

/-- Total ground-state Dyall energy of the sector with `m` active electrons,
    with doubly occupied core and empty virtual space. -/
noncomputable def sectorGroundEnergy (M : DyallModel) (m : ℕ) : ℝ :=
  M.const + (∑ i : Fin M.nCore, (2 : ℝ) * M.epsCore i) + M.activeEnergy m 0

/-- Zeroth-order energy `E₀` of the N-electron ground-state CASSCF reference. -/
noncomputable def referenceEnergy (M : DyallModel) : ℝ :=
  M.sectorGroundEnergy M.refActive

/-- Total electron number `N = 2 * nCore + refActive` of the reference. -/
def totalElectrons (M : DyallModel) : ℕ := 2 * M.nCore + M.refActive

/-- Ground-state Dyall energy of the sector with total electron number `N`
    (core doubly occupied, extra/fewer electrons placed in the active space). -/
noncomputable def groundStateEnergy (M : DyallModel) (N : ℕ) : ℝ :=
  M.sectorGroundEnergy (N - 2 * M.nCore)

/-- Neutral-system electron affinity `EA_N = E₀^(0),N - E₀^(0),N+1`, where
    `E₀^(0),N` and `E₀^(0),N+1` are the N- and (N+1)-electron ground-state
    CASSCF energies of the Dyall model. -/
noncomputable def electronAffinity (M : DyallModel) : ℝ :=
  M.groundStateEnergy M.totalElectrons - M.groundStateEnergy (M.totalElectrons + 1)

/-- Magnitude `|ε_i|` of a core orbital energy. -/
noncomputable def coreMagnitude (M : DyallModel) (i : Fin M.nCore) : ℝ :=
  |M.epsCore i|

/-- Minimum core-orbital energy magnitude `min_i |ε_i|`. -/
noncomputable def minCoreMagnitude (M : DyallModel) : ℝ :=
  Finset.min' (Finset.univ.image M.coreMagnitude) <| by
    refine ⟨M.coreMagnitude ⟨0, M.core_nonempty⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨⟨0, M.core_nonempty⟩, Finset.mem_univ _, rfl⟩

/-- An occupation configuration relative to the reference: core and virtual
    spatial-orbital occupations in `{0,1,2}`, an active-space electron number
    and an active-space level index, conserving total electron number. -/
structure Perturber (M : DyallModel) where
  coreOcc : Fin M.nCore → Fin 3
  virtOcc : Fin M.nVirt → Fin 3
  activeN : ℕ
  activeLevel : ℕ
  electron_number :
    (∑ i : Fin M.nCore, (coreOcc i).val) +
      (∑ a : Fin M.nVirt, (virtOcc a).val) + activeN =
      2 * M.nCore + M.refActive

namespace Perturber

variable {M : DyallModel} (P : M.Perturber)

/-- Number of core electrons removed from the doubly occupied core. -/
noncomputable def coreHoleCount : ℕ :=
  ∑ i : Fin M.nCore, (2 - (P.coreOcc i).val)

/-- Number of electrons occupying virtual orbitals. -/
noncomputable def virtCount : ℕ :=
  ∑ a : Fin M.nVirt, (P.virtOcc a).val

/-- Core contribution to the excitation energy relative to `E₀`:
    `∑_i (2 - n_i) |ε_i|`. -/
noncomputable def coreHoleEnergy : ℝ :=
  ∑ i : Fin M.nCore, (((2 - (P.coreOcc i).val : ℕ) : ℝ) * |M.epsCore i|)

/-- Virtual contribution to the excitation energy relative to `E₀`:
    `∑_a n_a ε_a`. -/
noncomputable def virtEnergy : ℝ :=
  ∑ a : Fin M.nVirt, ((P.virtOcc a).val : ℝ) * M.epsVirt a

/-- Active-space energy difference `E_act(P.activeN, level) - E_act(refActive, 0)`. -/
noncomputable def activeDifference : ℝ :=
  M.activeEnergy P.activeN P.activeLevel - M.activeEnergy M.refActive 0

/-- Zeroth-order energy `E_μ^(0)` of the perturber configuration. -/
noncomputable def configEnergy : ℝ :=
  M.const + (∑ i : Fin M.nCore, ((P.coreOcc i).val : ℝ) * M.epsCore i)
    + (∑ a : Fin M.nVirt, ((P.virtOcc a).val : ℝ) * M.epsVirt a)
    + M.activeEnergy P.activeN P.activeLevel

/-- Predicate for an external NEVPT2 perturber: at least one core electron is
    removed or at least one virtual electron is added, so the configuration lies
    outside the closed-core/empty-virtual reference sector. -/
def IsExternal : Prop :=
  0 < P.coreHoleCount + P.virtCount

/-- The second-order denominator `E₀ - E_μ^(0)`. -/
noncomputable def denominator : ℝ :=
  M.referenceEnergy - P.configEnergy

end Perturber

end DyallModel

/-- Second-order NEVPT2 contribution sum
    `E^(2) = ∑_μ |<Ψ₀|V̂|Φ_μ>|² / (E₀ - E_μ^(0))` over an explicit finite list of
    external perturbers. `V μ` is the real amplitude representing the matrix
    element `<Ψ₀|V̂|Φ_μ>` and `(V μ)^2` its squared modulus. -/
noncomputable def secondOrderEnergy {ι : Type*} (s : Finset ι)
    (E0 : ℝ) (Eμ : ι → ℝ) (V : ι → ℝ) : ℝ :=
  ∑ μ ∈ s, (V μ) ^ 2 / (E0 - Eμ μ)

/-- Package the second-order perturbation expansion data `(E₀, E₁, E₂)` in the
    shared kernel record `ChemLean.Kernel.PerturbationInterface`. -/
def nevpt2PerturbationInterface (E0 E1 E2 : ℝ) :
    ChemLean.Kernel.PerturbationInterface :=
  { E0 := E0, E1 := E1, E2 := E2 }

end NEVPT2


/-! ## Source file: `Statements.lean` -/
/-
  Main statements and proofs for TH-000226: NEVPT2 Dyall-Hamiltonian
  Nonzero-Denominator Condition.

  TH-000226 主陈述与证明：半正则基下 Dyall 零阶能量的 core/虚拟/活性分解、
  电子亲和势恒等式、活性扇区排序界，以及由
  `EA_N < min_i |ε_i|` 推出每个外部微扰态零阶激发能严格为正、二阶分母
  `E₀ - E_μ^(0)` 非零的主定理。
-/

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


/-! ## Source file: `Proofs/Witness.lean` -/
/-
  Concrete non-vacuity witnesses for TH-000226: NEVPT2 Dyall-Hamiltonian
  Nonzero-Denominator Condition.

  TH-000226 具体见证：显式单核心/单虚拟轨道 Dyall 模型实例，验证主定理的
  电子亲和势阈值假设非空且分母确实非零；并给出阈值相等时出现零分母入侵态
  的具体见证。
-/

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

