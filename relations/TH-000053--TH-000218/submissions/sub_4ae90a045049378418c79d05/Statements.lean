/-
  Statements and non-empty concrete witnesses for the relation between
  TH-000053 (Hartree–Fock SCF) and TH-000218 (exact Kohn–Sham IP / piecewise
  linearity).

  TH-000053 与 TH-000218 关系的声明与非空具体见证。
-/
import Proofs

namespace ChemRelation

open ChemLean.KSIPT

/-- **Primary relation declaration.**  Conditional composition of the
    right-hand exact Kohn–Sham fractional-charge affine law with the left-hand
    Hartree–Fock variational upper bound on one admissible integer interval,
    under the explicit endpoint exact-energy bridge premise.

    **主关系声明。** 在显式端点精确能量桥前提下，把右工件精确 Kohn–Sham 分数
    电荷仿射律与左工件 Hartree–Fock 变分上界在一个可容许整数区间上条件组合。 -/
theorem Result {State₀ State₁ : Type*}
    (S : ExactKSModel)
    (V₀ : HFSCF.HFRayleigh State₀) (V₁ : HFSCF.HFRayleigh State₁)
    {M : ℤ} (hM : ExactKSModel.IntervalAdmissible S M)
    (hbridge : bridgePremise S V₀ V₁ M)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ResultStatement S V₀ V₁ M δ :=
  result S V₀ V₁ hM hbridge hδ0 hδ1

namespace Witness

/-- A zero-energy concrete `HFRayleigh` instance: exact and HF energies both
    vanish, so its correlation energy is zero.

    一个零能量的具体 `HFRayleigh` 实例：精确能量与 HF 能量均为零，相关能为零。 -/
def witnessZeroHF : HFSCF.HFRayleigh ℝ where
  energy := fun _ => 0
  admissible := fun _ => True
  Eexact := 0
  exact_le := fun _ _ => le_rfl
  IsDeterminant := fun _ => True
  det_admissible := fun _ _ => trivial
  hf := 0
  hf_isDet := trivial
  hf_optimal := fun _ _ => le_rfl

/-- Concrete bridge at `M = -1` between the right `linearModel` and the
    left `exampleRayleighTight` (exact energy `1` at `M = -1`) and
    `exampleRayleighStrict` (exact energy `0` at `M + 1 = 0`).

    在 `M = -1` 处，把右工件 `linearModel` 与左工件 `exampleRayleighTight`
    （在 `M = -1` 处精确能量为 `1`）及 `exampleRayleighStrict`
    （在 `M + 1 = 0` 处精确能量为 `0`）具体桥接。 -/
theorem bridge_linear_strict :
    bridgePremise ExactKSModel.linearModel
      HFSCF.exampleRayleighTight HFSCF.exampleRayleighStrict (-1) := by
  constructor
  · simp [HFSCF.exampleRayleighTight, ExactKSModel.linearModel]
  · simp [HFSCF.exampleRayleighStrict, ExactKSModel.linearModel]

/-- Concrete bridge at `M = -1` between the right `linearModel` and
    `exampleRayleighTight` / `witnessZeroHF`.

    在 `M = -1` 处把右工件 `linearModel` 与左工件 `exampleRayleighTight` /
    `witnessZeroHF` 具体桥接。 -/
theorem bridge_linear_zero :
    bridgePremise ExactKSModel.linearModel
      HFSCF.exampleRayleighTight witnessZeroHF (-1) := by
  constructor
  · simp [HFSCF.exampleRayleighTight, ExactKSModel.linearModel]
  · simp [witnessZeroHF, ExactKSModel.linearModel]

/-- Non-empty concrete witness: the main relation `ChemRelation.Result`
    instantiated at `linearModel`, `M = -1`, `δ = 1/2`, with the left concrete
    instances `exampleRayleighTight` and `exampleRayleighStrict`.

    非空具体见证：把主关系 `ChemRelation.Result` 在 `linearModel`、`M = -1`、
    `δ = 1/2` 以及左工件具体实例 `exampleRayleighTight`、`exampleRayleighStrict`
    上实例化。 -/
theorem witness_Result :
    ResultStatement ExactKSModel.linearModel
      HFSCF.exampleRayleighTight HFSCF.exampleRayleighStrict (-1) (1 / 2) :=
  Result (State₀ := ℝ) (State₁ := ℝ) (M := -1) (δ := 1 / 2)
    ExactKSModel.linearModel
    HFSCF.exampleRayleighTight HFSCF.exampleRayleighStrict
    (ExactKSModel.linearModel_all_admissible (-1)) bridge_linear_strict
    (by norm_num) (by norm_num)

/-- Explicit numerical non-triviality check: at the witness point the
    right-hand fractional energy is `1/2`, the HF interpolation is `1`, the
    strict correlation energy is `-1`, and the exact HOMO/ionization values are
    `-1` and `1`.

    显式数值非平凡性检验：在见证点，右工件分数电荷能量为 `1/2`，HF 插值为 `1`，
    严格相关能为 `-1`，精确 HOMO 与电离能分别为 `-1` 与 `1`。 -/
theorem witness_values :
    ExactKSModel.linearModel.energy (((-1 : ℤ) : ℝ) + ((1 / 2 : ℝ))) = 1 / 2 ∧
    hfInterpolation HFSCF.exampleRayleighTight HFSCF.exampleRayleighStrict (1 / 2) = 1 ∧
    HFSCF.exampleRayleighStrict.correlationEnergy = -1 ∧
    ExactKSModel.linearModel.homoEnergy 0 = -1 ∧
    ExactKSModel.linearModel.ionizationEnergy 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ExactKSModel.linearModel]
    norm_num
  · simp [hfInterpolation, HFSCF.HFRayleigh.EHF, HFSCF.exampleRayleighTight,
      HFSCF.exampleRayleighStrict, HFSCF.exampleEnergy]
  · simp [HFSCF.HFRayleigh.correlationEnergy, HFSCF.HFRayleigh.EHF,
      HFSCF.exampleRayleighStrict, HFSCF.exampleEnergy]
  · simp [ExactKSModel.linearModel]
  · simp [ExactKSModel.linearModel]

/-- Equality case witness: with `exampleRayleighTight` and `witnessZeroHF`
    (both with zero correlation energy), the fractional-charge exact energy
    equals the HF interpolation at `M = -1`, `δ = 1/2`.

    等号情形见证：取相关能均为零的 `exampleRayleighTight` 与 `witnessZeroHF`，
    在 `M = -1`、`δ = 1/2` 处分数电荷精确能量等于 HF 插值。 -/
theorem witness_equality :
    ExactKSModel.linearModel.energy (((-1 : ℤ) : ℝ) + ((1 / 2 : ℝ))) =
      hfInterpolation HFSCF.exampleRayleighTight witnessZeroHF (1 / 2) := by
  have h := (Result (State₀ := ℝ) (State₁ := ℝ) (M := -1) (δ := 1 / 2)
      ExactKSModel.linearModel
      HFSCF.exampleRayleighTight witnessZeroHF
      (ExactKSModel.linearModel_all_admissible (-1)) bridge_linear_zero
      (by norm_num) (by norm_num)).2.2.2
  have hc0 : HFSCF.exampleRayleighTight.correlationEnergy = 0 :=
    HFSCF.exampleRayleighTight_correlationEnergy
  have hc1 : witnessZeroHF.correlationEnergy = 0 := by
    simp [witnessZeroHF, HFSCF.HFRayleigh.correlationEnergy, HFSCF.HFRayleigh.EHF]
  simpa using h hc0 hc1

/-- Boundary/exclusion witness: without the endpoint bridge, the interpolation
    inequality can fail.  With `witnessZeroHF` at both endpoints and `M = -1`,
    `δ = 1/2`, the bridge premise fails and the right-hand exact fractional
    energy `1/2` is not bounded by the HF interpolation `0`.

    边界/排除见证：没有端点桥前提时，插值不等式可以失效。两端点都取
    `witnessZeroHF`、`M = -1`、`δ = 1/2` 时桥前提失败，右工件精确分数能量 `1/2`
    不被 HF 插值 `0` 界住。 -/
theorem boundary_without_bridge :
    ¬ bridgePremise ExactKSModel.linearModel witnessZeroHF witnessZeroHF (-1) ∧
    ¬ (ExactKSModel.linearModel.energy (((-1 : ℤ) : ℝ) + ((1 / 2 : ℝ))) ≤
        hfInterpolation witnessZeroHF witnessZeroHF (1 / 2)) := by
  constructor
  · intro h
    have h1 : (0 : ℝ) = ExactKSModel.linearModel.energy (((-1 : ℤ) : ℝ)) :=
      bridgePremise_left h
    simp [ExactKSModel.linearModel] at h1
  · norm_num [ExactKSModel.linearModel, hfInterpolation, HFSCF.HFRayleigh.EHF,
      witnessZeroHF]

end Witness

end ChemRelation
