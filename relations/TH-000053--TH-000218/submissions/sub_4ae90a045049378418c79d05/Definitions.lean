/-
  ChemRelation — relation between TH-000053 (Hartree–Fock SCF theory) and
  TH-000218 (exact Kohn–Sham ionization-potential theorem and piecewise linearity).

  Bridge layer / 桥接层.

  The left hand (TH-000053) exposes an abstract variational-energy structure
  `HFSCF.HFRayleigh` with exact nonrelativistic energy `Eexact`, HF determinant
  energy `EHF` and correlation energy `Eexact - EHF`.  The right hand
  (TH-000218) exposes an abstract exact ground-state energy profile
  `ChemLean.KSIPT.ExactKSModel.energy : ℝ → ℝ` together with exact HOMO and
  fractional-charge affine laws.  There is no definitional identification of
  the two exact-energy objects in either card; the identification used by this
  relation is kept as the explicit bridge premise `bridgePremise`.

  左工件 TH-000053 给出抽象变分能量结构 `HFSCF.HFRayleigh`（精确非相对论能量
  `Eexact`、HF 行列式能量 `EHF`、相关能 `Eexact - EHF`）；右工件 TH-000218 给出
  精确基态能量曲线 `ChemLean.KSIPT.ExactKSModel.energy : ℝ → ℝ` 及精确 HOMO 与
  分数电荷仿射律。两张理论卡都没有把两个精确能量对象定义性地等同；本关系把所用
  识别保留为显式桥前提 `bridgePremise`。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.KSIPT

/-- Energy-unit convention for the relation: both sides work with real numbers;
    the left convention permits coherent SI, which is matched to the right
    artifact's coherent-SI joule values with no numerical conversion.

    关系的能量单位约定：两侧均以实数工作；左工件约定允许相干 SI，与右工件的
    相干 SI 焦耳数值匹配，不做数值换算。 -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "E_exact, E_HF, E_corr, I, ε_HOMO"
  unit := "coherent SI energy (joule); no numerical conversion"
  reference := "nonrelativistic exact electronic ground-state energies; no thermodynamic standard state"

/-- **Bridge premise.**  On the admissible integer interval `M`, the left-hand
    exact nonrelativistic energies of `V₀` and `V₁` are identified with the
    right-hand exact ground-state energy profile at the integer electron numbers
    `M` and `M + 1`.

    **桥前提。** 在可容许整数区间 `M` 上，把左工件 `V₀`、`V₁` 的精确非相对论能量
    分别与右工件精确基态能量曲线在整数电子数 `M` 与 `M + 1` 处的值识别。 -/
def bridgePremise {State₀ State₁ : Type*}
    (S : ExactKSModel) (V₀ : HFSCF.HFRayleigh State₀) (V₁ : HFSCF.HFRayleigh State₁)
    (M : ℤ) : Prop :=
  V₀.Eexact = S.energy (M : ℝ) ∧
    V₁.Eexact = S.energy (((M + 1 : ℤ)) : ℝ)

/-- Unpacking theorem for `bridgePremise`: left endpoint exact-energy alignment.
    桥前提解包定理：左端点精确能量对齐。 -/
theorem bridgePremise_left {State₀ State₁ : Type*}
    {S : ExactKSModel} {V₀ : HFSCF.HFRayleigh State₀} {V₁ : HFSCF.HFRayleigh State₁}
    {M : ℤ} (h : bridgePremise S V₀ V₁ M) :
    V₀.Eexact = S.energy (M : ℝ) :=
  h.1

/-- Unpacking theorem for `bridgePremise`: right endpoint exact-energy alignment.
    桥前提解包定理：右端点精确能量对齐。 -/
theorem bridgePremise_right {State₀ State₁ : Type*}
    {S : ExactKSModel} {V₀ : HFSCF.HFRayleigh State₀} {V₁ : HFSCF.HFRayleigh State₁}
    {M : ℤ} (h : bridgePremise S V₀ V₁ M) :
    V₁.Eexact = S.energy (((M + 1 : ℤ)) : ℝ) :=
  h.2

/-- Under the bridge, the left-hand variational HF upper bounds
    `E_exact ≤ E_HF` transfer to the right-hand integer exact energies.

    在桥前提下，左工件的变分 HF 上界 `E_exact ≤ E_HF` 传递为右工件整数电子数处
    的精确能量上界。 -/
theorem hf_bound_of_bridge {State₀ State₁ : Type*}
    {S : ExactKSModel} {V₀ : HFSCF.HFRayleigh State₀} {V₁ : HFSCF.HFRayleigh State₁}
    {M : ℤ} (h : bridgePremise S V₀ V₁ M) :
    S.energy (M : ℝ) ≤ V₀.EHF ∧ S.energy (((M + 1 : ℤ)) : ℝ) ≤ V₁.EHF := by
  constructor
  · rw [← bridgePremise_left h]
    exact HFSCF.HFRayleigh.hf_energy_ge_exact V₀
  · rw [← bridgePremise_right h]
    exact HFSCF.HFRayleigh.hf_energy_ge_exact V₁

/-- Convex interpolation of the two left-hand HF energies at fractional charge
    `δ ∈ [0, 1]`.  This is the quantity compared with the right-hand exact
    fractional-charge energy `S.energy (M + δ)`.

    两个左工件 HF 能量在分数电荷 `δ ∈ [0, 1]` 处的凸插值，用于与右工件精确分数
    电荷能量 `S.energy (M + δ)` 比较。 -/
def hfInterpolation {State₀ State₁ : Type*}
    (V₀ : HFSCF.HFRayleigh State₀) (V₁ : HFSCF.HFRayleigh State₁) (δ : ℝ) : ℝ :=
  (1 - δ) * V₀.EHF + δ * V₁.EHF

/-- The conditional-composition statement on one admissible integer interval:
    (1) the right-hand exact HOMO/ionization law at the upper integer endpoint;
    (2) the left-hand HF endpoint upper bounds transferred through the bridge;
    (3) the fractional-charge exact energy bounded by `hfInterpolation`;
    (4) equality of the fractional-charge law when both endpoint correlation
    energies vanish.

    单个可容许整数区间上的条件组合命题：(1) 右工件在上端整数处的精确 HOMO/电离势
    定律；(2) 经桥前提传递的左工件 HF 端点上界；(3) 分数电荷精确能量被
    `hfInterpolation` 界住；(4) 两端点相关能均为零时分数电荷等式成立。 -/
def ResultStatement {State₀ State₁ : Type*}
    (S : ExactKSModel) (V₀ : HFSCF.HFRayleigh State₀) (V₁ : HFSCF.HFRayleigh State₁)
    (M : ℤ) (δ : ℝ) : Prop :=
  (-S.homoEnergy (M + 1) =
      S.energy (M : ℝ) - S.energy (((M + 1 : ℤ)) : ℝ) ∧
    S.energy (M : ℝ) - S.energy (((M + 1 : ℤ)) : ℝ) =
        S.ionizationEnergy (M + 1) ∧
    0 < S.ionizationEnergy (M + 1)) ∧
  (S.energy (M : ℝ) ≤ V₀.EHF ∧
    S.energy (((M + 1 : ℤ)) : ℝ) ≤ V₁.EHF) ∧
  (S.energy ((M : ℝ) + δ) ≤ hfInterpolation V₀ V₁ δ) ∧
  ((V₀.correlationEnergy = 0 → V₁.correlationEnergy = 0 →
    S.energy ((M : ℝ) + δ) = hfInterpolation V₀ V₁ δ))

end ChemRelation
