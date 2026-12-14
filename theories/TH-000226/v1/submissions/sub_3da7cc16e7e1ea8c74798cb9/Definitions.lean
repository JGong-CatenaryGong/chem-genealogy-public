/-
  Definitions for TH-000226: NEVPT2 Dyall-Hamiltonian Nonzero-Denominator Condition.

  TH-000226 定义层：半正则轨道下的 core/虚拟轨道能、保留完整活性空间双电子
  Hamilton 量的 Dyall 零阶能谱接口、中性体系电子亲和势、外部微扰组态与二阶
  NEVPT2 能量求和。量纲/单位约定复用 `ChemLean.Kernel.Units`，微扰能量记录
  复用 `ChemLean.Kernel.PerturbationInterface`。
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
