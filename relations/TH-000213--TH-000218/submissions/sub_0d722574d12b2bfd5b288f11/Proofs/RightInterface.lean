/-
  Right interface copy — theory TH-000218, version 1,
  submission sub_d5d7acaa53073d1c1f73a00a.

  Declaration names and signatures are those of the accepted artifact; proofs are
  copied verbatim from the accepted sources and compiled here against kernel-1.0.0,
  leanprover/lean4:v4.36.0 (Mathlib v4.36.0).
-/
import ChemLean.Kernel.Units
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
  ChemLean — Exact Kohn–Sham ionization-potential theorem and piecewise linearity
  (TH-000218), definitions.

  精确 Kohn–Sham 电离势定理与分段线性：定义。

  Numerical energies are real values in coherent SI joules.  `energyQuantity`,
  `homoQuantity` and `ionizationQuantity` expose the same values with the shared
  kernel energy dimension.  The physical laws reported on the Theory Card are
  explicit fields of `ExactKSModel`; no derivation from an unformalized many-body
  Hamiltonian is claimed.

  数值能量采用相干 SI 单位焦耳；`energyQuantity`、`homoQuantity` 和
  `ionizationQuantity` 以共享 kernel 的能量量纲暴露同一数值。理论卡报告的物理定律是
  `ExactKSModel` 的显式字段，不声称从未形式化的多体 Hamilton 量推导它们。
-/

namespace ChemLean.KSIPT

open ChemLean.Kernel

/-- Coherent-SI energy quantities, used at the kernel interface. -/
abbrev Energy : Type := Quantity Dimension.energy

/--
Data and exact-theory laws for a fractional-electron Kohn–Sham model.

`GroundState` records existence of an integer-electron ground state, while
`AllowedMixture M δ` records the allowed statistical mixture between the `M`- and
`(M+1)`-electron ground states.  The four `Exact...` propositions and their proof
fields make the physical setting explicit: exact interacting and Kohn–Sham systems,
exact ground states, and the usual Coulombic external potential.

The fields `homo_energy`, `energy_ionization`, `ionizationEnergy_pos` and
`energy_affine` are the two exact physical laws stated on the Theory Card.  They
are hypotheses of this mathematical model, not conclusions derived here from a
Hilbert-space Hamiltonian.
-/
structure ExactKSModel where
  energy : ℝ → ℝ
  homoEnergy : ℤ → ℝ
  ionizationEnergy : ℤ → ℝ
  GroundState : ℤ → Prop
  AllowedMixture : ℤ → ℝ → Prop
  ExactInteractingSystem : Prop
  ExactKohnShamSystem : Prop
  ExactGroundStates : Prop
  UsualCoulombExternalPotential : Prop
  exactInteractingSystem : ExactInteractingSystem
  exactKohnShamSystem : ExactKohnShamSystem
  exactGroundStates : ExactGroundStates
  usualCoulombExternalPotential : UsualCoulombExternalPotential
  homo_energy : ∀ N : ℤ, GroundState N → GroundState (N - 1) →
    -homoEnergy N = energy ((N - 1 : ℤ) : ℝ) - energy (N : ℝ)
  energy_ionization : ∀ N : ℤ, GroundState N → GroundState (N - 1) →
    energy ((N - 1 : ℤ) : ℝ) - energy (N : ℝ) = ionizationEnergy N
  ionizationEnergy_pos : ∀ N : ℤ, GroundState N → GroundState (N - 1) →
    0 < ionizationEnergy N
  energy_affine : ∀ (M : ℤ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    GroundState M → GroundState (M + 1) → AllowedMixture M δ →
    energy ((M : ℝ) + δ) =
      (1 - δ) * energy (M : ℝ) + δ * energy ((M + 1 : ℤ) : ℝ)

namespace ExactKSModel

/-- Every fraction in the closed unit interval over `M` has the required endpoint
    ground states and an allowed statistical mixture. -/
def IntervalAdmissible (S : ExactKSModel) (M : ℤ) : Prop :=
  S.GroundState M ∧ S.GroundState (M + 1) ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → S.AllowedMixture M δ

/-- Exact ground-state energy as a kernel energy quantity. -/
def energyQuantity (S : ExactKSModel) (x : ℝ) : Energy := ⟨S.energy x⟩

/-- Exact Kohn–Sham HOMO energy as a kernel energy quantity. -/
def homoQuantity (S : ExactKSModel) (N : ℤ) : Energy := ⟨S.homoEnergy N⟩

/-- First ionization energy as a kernel energy quantity. -/
def ionizationQuantity (S : ExactKSModel) (N : ℤ) : Energy := ⟨S.ionizationEnergy N⟩

end ExactKSModel

/-- Slope on the interval immediately to the right of integer `M`, in joules per
    unit electron number. -/
def rightSlope (E : ℝ → ℝ) (M : ℤ) : ℝ :=
  E ((M + 1 : ℤ) : ℝ) - E (M : ℝ)

/-- Slope on the interval immediately to the left of integer `M`, in joules per
    unit electron number. -/
def leftSlope (E : ℝ → ℝ) (M : ℤ) : ℝ :=
  E (M : ℝ) - E ((M - 1 : ℤ) : ℝ)

/-- Difference of right and left interval slopes.  It may be zero or nonzero;
    this definition does not assert that every exact system has a kink. -/
def derivativeJump (E : ℝ → ℝ) (M : ℤ) : ℝ :=
  rightSlope E M - leftSlope E M

/-- A concrete continuous energy curve with unequal one-sided interval slopes at
    zero: `-x` for `x ≤ 0` and `-2x` for `x ≥ 0`. -/
noncomputable def kinkEnergy (x : ℝ) : ℝ := -(3 * x) / 2 - |x| / 2

end ChemLean.KSIPT

/-
  Mathematical consequences of the exact fractional-charge affine law.

  精确分数电荷仿射律的数学推论。
-/

namespace ChemLean.KSIPT

open ChemLean.Kernel
open Filter
open Set

namespace ExactKSModel

/-- Unpack the card's affine law from `IntervalAdmissible`. -/
theorem energy_affine_of_admissible (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    S.energy ((M : ℝ) + δ) =
      (1 - δ) * S.energy (M : ℝ) + δ * S.energy ((M + 1 : ℤ) : ℝ) :=
  S.energy_affine M δ hδ0 hδ1 hM.1 hM.2.1 (hM.2.2 δ hδ0 hδ1)

/-- On an admissible interval, the affine law can be written using its right slope:
    $E(M+\delta)=E(M)+\delta\,[E(M+1)-E(M)]$. -/
theorem energy_eq_add_rightSlope (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    S.energy ((M : ℝ) + δ) = S.energy (M : ℝ) + δ * rightSlope S.energy M := by
  rw [energy_affine_of_admissible S hM hδ0 hδ1]
  simp only [rightSlope, Int.cast_add, Int.cast_one]
  ring

/-- At the left endpoint the affine formula returns `E(M)`. -/
theorem energy_affine_zero (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) :
    S.energy ((M : ℝ) + 0) =
      (1 - 0) * S.energy (M : ℝ) + 0 * S.energy ((M + 1 : ℤ) : ℝ) :=
  energy_affine_of_admissible S hM (le_refl 0) zero_le_one

/-- At the right endpoint the affine formula returns `E(M+1)`. -/
theorem energy_affine_one (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) :
    S.energy ((M : ℝ) + 1) =
      (1 - 1) * S.energy (M : ℝ) + 1 * S.energy ((M + 1 : ℤ) : ℝ) :=
  energy_affine_of_admissible S hM zero_le_one (le_refl 1)

/-- The exact energy is continuous on every admissible closed integer interval.
    This is proved by identifying it there with an explicitly continuous affine
    function, not by adding continuity as a model field. -/
theorem continuousOn_energy_interval (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) :
    ContinuousOn S.energy (Icc (M : ℝ) ((M + 1 : ℤ) : ℝ)) := by
  let affine : ℝ → ℝ := fun x =>
    (1 - (x - (M : ℝ))) * S.energy (M : ℝ) +
      (x - (M : ℝ)) * S.energy ((M + 1 : ℤ) : ℝ)
  have haffine : Continuous affine := by
    exact (continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const |>.add
      ((continuous_id.sub continuous_const).mul continuous_const)
  apply haffine.continuousOn.congr
  intro x hx
  have hx0 : (M : ℝ) ≤ x := hx.1
  have hx1 : x ≤ (M : ℝ) + 1 := by
    simpa only [Int.cast_add, Int.cast_one] using hx.2
  have hδ0 : 0 ≤ x - (M : ℝ) := sub_nonneg.mpr hx0
  have hδ1 : x - (M : ℝ) ≤ 1 := by linarith
  have h := energy_affine_of_admissible S hM hδ0 hδ1
  have hmx : (M : ℝ) + (x - (M : ℝ)) = x := by ring
  rw [hmx] at h
  exact h

/-- If every adjacent integer interval is admissible, the exact energy is
    continuous on all of `ℝ`.  Closed unit intervals form a locally finite cover;
    continuity on each interval therefore glues to global continuity, including
    at integer endpoints where the two slopes need not agree. -/
theorem continuous_energy (S : ExactKSModel)
    (h_all : ∀ M : ℤ, IntervalAdmissible S M) : Continuous S.energy := by
  let intervals : ℤ → Set ℝ := fun M => Icc (M : ℝ) ((M + 1 : ℤ) : ℝ)
  have htop : Tendsto (fun M : ℤ => (M : ℝ)) atTop atTop :=
    tendsto_intCast_atTop_atTop
  have hbot0 : Tendsto (fun M : ℤ => (M : ℝ)) atBot atBot :=
    tendsto_intCast_atBot_iff.mpr tendsto_id
  have hbot : Tendsto (fun M : ℤ => ((M + 1 : ℤ) : ℝ)) atBot atBot := by
    simpa only [Int.cast_add, Int.cast_one] using
      (tendsto_atBot_add_const_right atBot (1 : ℝ) hbot0)
  have hlocal : LocallyFinite intervals := by
    exact locallyFinite_Icc_of_tendsto htop hbot
  have hcover : (⋃ M : ℤ, intervals M) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨Int.floor x, Int.floor_le x, ?_⟩
    have hx := (Int.lt_floor_add_one x).le
    simpa only [intervals, Int.cast_add, Int.cast_one] using hx
  apply hlocal.continuous hcover
  · intro M
    exact isClosed_Icc
  · intro M
    exact continuousOn_energy_interval S (h_all M)

end ExactKSModel

end ChemLean.KSIPT

/-
  ChemLean — Exact Kohn–Sham ionization-potential theorem and piecewise linearity
  (TH-000218), card-facing results.

  精确 Kohn–Sham 电离势定理与分段线性：理论卡面向结果。

  `homo_ionization` exposes the exact HOMO/ionization law with its ground-state
  hypotheses.  `energy_affine_of_admissible` exposes the mixed-state affine law.
  `continuousOn_energy_interval` and `continuous_energy` are mathematical
  consequences of that law.  The primary `exact_kohn_sham_package` combines the
  two physical statements with global continuity under the explicit hypothesis
  that every integer interval is admissible.

  `homo_ionization` 以基态存在假设暴露精确 HOMO/电离势定律；
  `energy_affine_of_admissible` 暴露统计混合态仿射律；
  `continuousOn_energy_interval` 与 `continuous_energy` 是该定律的数学推论。
  主定理 `exact_kohn_sham_package` 在“每个整数区间均可容许”的显式假设下，
  合并两条物理陈述与全局连续性。
-/

namespace ChemLean.KSIPT

open ChemLean.Kernel

namespace ExactKSModel

/-- Exact Kohn–Sham HOMO ionization-potential theorem.  The two energy equalities
    and positivity of the first ionization energy are kept together. -/
theorem homo_ionization (S : ExactKSModel) {N : ℤ}
    (hN : S.GroundState N) (hNm1 : S.GroundState (N - 1)) :
    -S.homoEnergy N = S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) ∧
      S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) = S.ionizationEnergy N ∧
      0 < S.ionizationEnergy N :=
  ⟨S.homo_energy N hN hNm1,
    S.energy_ionization N hN hNm1,
    S.ionizationEnergy_pos N hN hNm1⟩

/-- The abbreviated exact relation $-\epsilon_{\mathrm{HOMO}}=I$. -/
theorem homo_eq_ionization (S : ExactKSModel) {N : ℤ}
    (hN : S.GroundState N) (hNm1 : S.GroundState (N - 1)) :
    -S.homoEnergy N = S.ionizationEnergy N :=
  (S.homo_energy N hN hNm1).trans (S.energy_ionization N hN hNm1)

/-- The first ionization energy is strictly positive whenever the two required
    ground states exist. -/
theorem ionization_pos (S : ExactKSModel) {N : ℤ}
    (hN : S.GroundState N) (hNm1 : S.GroundState (N - 1)) :
    0 < S.ionizationEnergy N :=
  S.ionizationEnergy_pos N hN hNm1

/--
Primary packaged result.  Under exact interacting/Kohn–Sham ground-state physics
(recorded by `S`) and admissibility of every adjacent integer interval (`h_all`):

1. whenever the `N`- and `(N-1)`-electron ground states exist,
   $-\epsilon_{\mathrm{HOMO}}=E(N-1)-E(N)=I$ and $I>0$;
2. for $0\leq\delta\leq1$, $E(M+\delta)=(1-\delta)E(M)+\delta E(M+1)$;
3. $E$ is continuous on `ℝ`.

The separate theorems above and in `Proofs/Continuity.lean` retain the card's
local ground-state and mixture conditions without requiring `h_all`.
-/
theorem exact_kohn_sham_package (S : ExactKSModel)
    (h_all : ∀ M : ℤ, IntervalAdmissible S M) :
    (∀ N : ℤ, S.GroundState N → S.GroundState (N - 1) →
      -S.homoEnergy N = S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) ∧
        S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) = S.ionizationEnergy N ∧
        0 < S.ionizationEnergy N) ∧
    (∀ (M : ℤ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      S.energy ((M : ℝ) + δ) =
        (1 - δ) * S.energy (M : ℝ) + δ * S.energy ((M + 1 : ℤ) : ℝ)) ∧
    Continuous S.energy := by
  refine ⟨?_, ?_, continuous_energy S h_all⟩
  · intro N hN hNm1
    exact homo_ionization S hN hNm1
  · intro M δ hδ0 hδ1
    exact energy_affine_of_admissible S (h_all M) hδ0 hδ1

end ExactKSModel

end ChemLean.KSIPT

/-
  Concrete non-triviality checks for TH-000218.

  TH-000218 的具体非平凡性检查。
-/

namespace ChemLean.KSIPT

open ChemLean.Kernel

namespace ExactKSModel

/-- A nonempty exact-model instance with globally affine energy `E(x) = -x`,
    unit positive ionization energy, and HOMO energy `-1`. -/
def linearModel : ExactKSModel where
  energy := fun x => -x
  homoEnergy := fun _ => -1
  ionizationEnergy := fun _ => 1
  GroundState := fun _ => True
  AllowedMixture := fun _ _ => True
  ExactInteractingSystem := True
  ExactKohnShamSystem := True
  ExactGroundStates := True
  UsualCoulombExternalPotential := True
  exactInteractingSystem := True.intro
  exactKohnShamSystem := True.intro
  exactGroundStates := True.intro
  usualCoulombExternalPotential := True.intro
  homo_energy := by
    intro N _ _
    simp only [neg_neg, Int.cast_sub, Int.cast_one]
    ring
  energy_ionization := by
    intro N _ _
    simp only [Int.cast_sub, Int.cast_one]
    ring
  ionizationEnergy_pos := by
    intro _ _ _
    norm_num
  energy_affine := by
    intro M δ _ _ _ _ _
    simp only [Int.cast_add, Int.cast_one]
    ring

/-- Every integer interval of `linearModel` is admissible. -/
theorem linearModel_all_admissible : ∀ M : ℤ, IntervalAdmissible linearModel M := by
  intro M
  refine ⟨True.intro, True.intro, ?_⟩
  intro _ _ _
  exact True.intro

/-- Model-instantiation check of the exact HOMO/ionization theorem. -/
theorem linearModel_ionization_check :
    -linearModel.homoEnergy 2 = linearModel.ionizationEnergy 2 ∧
      0 < linearModel.ionizationEnergy 2 := by
  exact ⟨homo_eq_ionization linearModel True.intro True.intro,
    ionization_pos linearModel True.intro True.intro⟩

/-- The packaged primary theorem yields global continuity for the concrete model. -/
theorem linearModel_global_continuity : Continuous linearModel.energy :=
  (exact_kohn_sham_package linearModel linearModel_all_admissible).2.2

/-- The packaged primary theorem yields the fractional-charge affine law for the
    concrete model at `M = 2` and `δ = 1/2`. -/
theorem linearModel_affine_check :
    linearModel.energy (((2 : ℤ) : ℝ) + (1 / 2 : ℝ)) =
      (1 - (1 / 2 : ℝ)) * linearModel.energy (2 : ℤ) +
        (1 / 2 : ℝ) * linearModel.energy ((2 + 1 : ℤ) : ℝ) := by
  exact (exact_kohn_sham_package linearModel linearModel_all_admissible).2.1
    2 (1 / 2) (by norm_num) (by norm_num)

/-- The globally affine model has no slope jump. -/
theorem linearModel_slope_jump (M : ℤ) : derivativeJump linearModel.energy M = 0 := by
  simp only [derivativeJump, rightSlope, leftSlope, linearModel,
    Int.cast_add, Int.cast_sub, Int.cast_one]
  ring

end ExactKSModel

/-- A concrete kink has derivative jump `-1` at zero: the right slope is `-2`
    and the left slope is `-1`. -/
theorem kink_slope_jump : derivativeJump kinkEnergy 0 = -1 := by
  norm_num [derivativeJump, rightSlope, leftSlope, kinkEnergy]

/-- Unequal one-sided integer-interval slopes are genuinely possible. -/
theorem kink_slope_jump_ne_zero : derivativeJump kinkEnergy 0 ≠ 0 := by
  rw [kink_slope_jump]
  norm_num

end ChemLean.KSIPT
