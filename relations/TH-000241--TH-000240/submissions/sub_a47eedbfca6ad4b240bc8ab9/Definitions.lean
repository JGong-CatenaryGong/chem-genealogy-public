/-
  ChemRelation — relation between TH-000241 (Herzberg–Teller Non-Condon
  Radiative Activation of a Dark State) and TH-000240 (Two-Site Frenkel Exciton
  Bright and Dark State Selection).

  Bridge layer / 桥接层.

  The left artifact exposes the first-order transition-dipole model
  `HTVIB.Model E` with `μ(Q) = μ₀ + Q • b`, rate `k_r(Q) = C ‖μ(Q)‖²`,
  the Condon-dark condition `μ₀ = 0`, pointwise activation for `b ≠ 0`, `Q ≠ 0`,
  and the ensemble average over a zero-mean probability-measure environment.
  The right artifact exposes the pure two-site Frenkel selection rules: for
  parallel dipoles `μ_1 = μ_2 = μ`, `μ_+ = (μ_1+μ_2)/√2` has squared norm
  `2|μ|²` and `μ_- = (μ_1-μ_2)/√2 = 0` is dark; the radiative rate is
  `k_rad = κ |μ|²`.

  Both sides share the quadratic rate functional `k ∝ |μ|²`, but neither
  interface identifies the left model data `(C, μ₀, b)` with the right
  `(κ, μ, μ_±)`.  That identification is kept as the explicit bridge premise
  `bridgePremise Mplus Mminus κ μ`.  The left vector space is instantiated at
  `EuclideanSpace ℝ (Fin 3)` so that the right `Dipole = Fin 3 → ℝ` embeds via
  `euclid` with the proved norm identity `‖euclid μ‖² = dipoleNormSq μ`.

  左工件给出对单个活性核坐标 `Q` 的一阶跃迁偶极模型 `HTVIB.Model E`：
  `μ(Q)=μ₀+Q•b`、速率 `k_r(Q)=C‖μ(Q)‖²`、Condon 暗态条件 `μ₀=0`、`b≠0`
  且 `Q≠0` 时的点态激活，以及零均值概率测度环境下的系综平均。右工件给出
  纯二位点 Frenkel 选择定则：对平行偶极 `μ_1=μ_2=μ`，亮态
  `μ_+=(μ_1+μ_2)/√2` 的平方范数为 `2|μ|²`，暗态
  `μ_-=(μ_1-μ_2)/√2=0`；辐射速率为 `k_rad=κ|μ|²`。

  两侧共享二次速率泛函 `k ∝ |μ|²`，但两张接口都没有把左工件的模型数据
  `(C, μ₀, b)` 与右工件的 `(κ, μ, μ_±)` 识别起来。本关系把这一识别保留为
  显式桥前提 `bridgePremise Mplus Mminus κ μ`。左工件的矢量空间实例化在
  `EuclideanSpace ℝ (Fin 3)` 上，右工件的 `Dipole = Fin 3 → ℝ` 通过 `euclid`
  嵌入，并证明范数恒等式 `‖euclid μ‖² = dipoleNormSq μ`。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

namespace ChemRelation

open MeasureTheory

/-- Unit/coordinate convention for the relation: left and right rates share the
same coherent rate unit (s⁻¹), dipole vectors use one coherent dipole unit,
and the left nuclear coordinate `Q` uses one coherent length unit.  The right
dipole space `Fin 3 → ℝ` is read through `EuclideanSpace ℝ (Fin 3)` with the
sum-of-squares norm; no numerical conversion, orientation averaging or fitting
is introduced.

关系单位/坐标约定：左右两侧速率取同一相干速率单位（s⁻¹），偶极矢量取同一
相干偶极单位，左工件核坐标 `Q` 取同一相干长度单位。右工件偶极空间
`Fin 3 → ℝ` 通过 `EuclideanSpace ℝ (Fin 3)` 及其平方和范数解释；不做数值
换算、取向平均或拟合。 -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "C, κ, μ₀, b, μ, μ_±, Q, k_r, k_rad"
  unit := "rates in s⁻¹; dipoles in one coherent dipole unit; Q in one coherent length unit"
  reference := "fixed electronic states and fixed geometry at Q = 0; right fixed-geometry Frenkel dipole; no numerical conversion"

/-- Embedding of the right-hand dipole space `FRENKEL2.Dipole = Fin 3 → ℝ` into
the left-hand inner-product-space carrier `EuclideanSpace ℝ (Fin 3)` using the
Euclidean (`ℓ²`) inner product.

把右工件偶极空间 `FRENKEL2.Dipole = Fin 3 → ℝ` 通过欧氏（`ℓ²`）内积嵌入左
工件的实内积空间载体 `EuclideanSpace ℝ (Fin 3)`。 -/
def euclid (μ : FRENKEL2.Dipole) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 μ

/-- Componentwise value of `euclid μ`. -/
theorem euclid_apply (μ : FRENKEL2.Dipole) (i : Fin 3) : euclid μ i = μ i :=
  rfl

/-- Norm-squared alignment between the left Euclidean space and the right
sum-of-squares dipole norm: `‖euclid μ‖² = Σ_k μ_k² = dipoleNormSq μ`.

左欧氏空间范数平方与右工件平方和偶极范数对齐：
`‖euclid μ‖² = Σ_k μ_k² = dipoleNormSq μ`。 -/
theorem norm_sq_euclid (μ : FRENKEL2.Dipole) :
    ‖euclid μ‖ ^ 2 = FRENKEL2.dipoleNormSq μ := by
  unfold euclid FRENKEL2.dipoleNormSq FRENKEL2.dipoleDot
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [sq]

/-- **Explicit bridge premise.**  The left first-order Herzberg–Teller models
for the `+` and `-` states share the proportionality constant `κ` of the right
Frenkel model and the same linear nuclear-coordinate derivative `b`, while
their zero-displacement dipoles are identified with the right transition
dipoles `μ_+ = (μ+μ)/√2` and `μ_- = (μ-μ)/√2` through `euclid`.

**显式桥前提。** 左工件对应 `+`、`-` 态的两个一阶 Herzberg–Teller 模型共享
同一比例常数 `κ`（与右 Frenkel 模型相同）和同一个线性核坐标导数 `b`，其零位移
偶极通过 `euclid` 分别识别为右工件跃迁偶极
`μ_+ = (μ+μ)/√2` 与 `μ_- = (μ-μ)/√2`。 -/
def bridgePremise
    (Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3)))
    (κ : ℝ) (μ : FRENKEL2.Dipole) : Prop :=
  Mplus.C = κ ∧ Mminus.C = κ ∧
    Mplus.mu0 = euclid (FRENKEL2.muPlus μ μ) ∧
    Mminus.mu0 = euclid (FRENKEL2.muMinus μ μ) ∧
    Mplus.b = Mminus.b

/-- Unpacking theorem: the bridge gives the left `+`-model constant `C = κ`.
桥前提解包定理：桥给出左 `+` 模型常数 `C = κ`。 -/
theorem bridgePremise_C_plus
    {Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3))}
    {κ : ℝ} {μ : FRENKEL2.Dipole}
    (h : bridgePremise Mplus Mminus κ μ) : Mplus.C = κ :=
  h.1

/-- Unpacking theorem: the bridge gives the left `-`-model constant `C = κ`.
桥前提解包定理：桥给出左 `-` 模型常数 `C = κ`。 -/
theorem bridgePremise_C_minus
    {Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3))}
    {κ : ℝ} {μ : FRENKEL2.Dipole}
    (h : bridgePremise Mplus Mminus κ μ) : Mminus.C = κ :=
  h.2.1

/-- Unpacking theorem: the bridge aligns the left `+`-model zero-displacement
dipole with `euclid (muPlus μ μ)`.
桥前提解包定理：桥把左 `+` 模型零位移偶极对齐到 `euclid (muPlus μ μ)`。 -/
theorem bridgePremise_mu0_plus
    {Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3))}
    {κ : ℝ} {μ : FRENKEL2.Dipole}
    (h : bridgePremise Mplus Mminus κ μ) :
    Mplus.mu0 = euclid (FRENKEL2.muPlus μ μ) :=
  h.2.2.1

/-- Unpacking theorem: the bridge aligns the left `-`-model zero-displacement
dipole with `euclid (muMinus μ μ)`.
桥前提解包定理：桥把左 `-` 模型零位移偶极对齐到 `euclid (muMinus μ μ)`。 -/
theorem bridgePremise_mu0_minus
    {Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3))}
    {κ : ℝ} {μ : FRENKEL2.Dipole}
    (h : bridgePremise Mplus Mminus κ μ) :
    Mminus.mu0 = euclid (FRENKEL2.muMinus μ μ) :=
  h.2.2.2.1

/-- Unpacking theorem: the bridge gives the same linear derivative `b` in both
left models.
桥前提解包定理：桥给出两个左模型相同的线性导数 `b`。 -/
theorem bridgePremise_b_eq
    {Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3))}
    {κ : ℝ} {μ : FRENKEL2.Dipole}
    (h : bridgePremise Mplus Mminus κ μ) : Mplus.b = Mminus.b :=
  h.2.2.2.2

/-- **Primary relation statement.**  Under the explicit bridge premise
`bridgePremise Mplus Mminus κ μ`, the right parallel-dipole selection rules
and radiative-rate laws compose with the left first-order Herzberg–Teller
Condon-dark results as follows:

1. the right parallel selection rules hold (`ParallelSelection μ` and
   `ParallelRadiativeSelection κ μ`);
2. the left `-` model aligned with the right parallel dark dipole `μ_-` is
   Condon-dark (`Mminus.IsCondonDark`), its `Q = 0` rate equals the right dark
   rate `FRENKEL2.radiativeRate κ (muMinus μ μ) = 0`, and its `Q = 0` rate
   vanishes;
3. the left `+` model aligned with the right parallel bright dipole `μ_+`
   has `Q = 0` rate equal to the right bright rate
   `FRENKEL2.radiativeRate κ (muPlus μ μ) = 2 * FRENKEL2.monomerRate κ μ`,
   and this rate is positive whenever `0 < dipoleNormSq μ`;
4. for every `Q`, the Condon-dark left rate is `κ ‖b‖² Q²`, hence strictly
   positive when `Q ≠ 0` and `b ≠ 0` (Herzberg–Teller activation of the right
   parallel dark state);
5. for a zero-mean environment `Γ₁`, the mean dark-state rate is
   `κ ‖b‖² Γ₁.variance`; two zero-mean environments with `b ≠ 0` and different variances
   have different mean rates; and a zero-mean environment with positive
   variance and `b ≠ 0` has strictly positive mean dark-state rate, while the
   right fixed-geometry dark rate remains `0`.

**主关系陈述。** 在显式桥前提 `bridgePremise Mplus Mminus κ μ` 下，右工件
平行偶极选择定则与辐射速率规律和左工件一阶 Herzberg–Teller Condon 暗态结果
作如下条件组合：

1. 右工件平行选择定则成立（`ParallelSelection μ` 与
   `ParallelRadiativeSelection κ μ`）；
2. 与右工件平行暗态偶极 `μ_-` 对齐的左 `-` 模型为 Condon 暗态
   （`Mminus.IsCondonDark`），其 `Q=0` 速率等于右暗态速率
   `FRENKEL2.radiativeRate κ (muMinus μ μ) = 0`，且 `Q=0` 速率为零；
3. 与右工件平行亮态偶极 `μ_+` 对齐的左 `+` 模型在 `Q=0` 的速率等于右亮态
   速率 `FRENKEL2.radiativeRate κ (muPlus μ μ) = 2 * FRENKEL2.monomerRate κ μ`，
   且当 `0 < dipoleNormSq μ` 时该速率严格为正；
4. 对任意 `Q`，Condon 暗态左速率为 `κ ‖b‖² Q²`，因此当 `Q ≠ 0` 且 `b ≠ 0`
   时严格为正（右工件平行暗态的 Herzberg–Teller 激活）；
5. 对零均值环境 `Γ₁`，暗态平均速率为 `κ ‖b‖² Γ₁.variance`；两个零均值、`b ≠ 0` 且方差
   不同的环境具有不同平均速率；零均值、正方差且 `b ≠ 0` 的环境具有严格正的
   暗态平均速率，而右工件固定几何暗态速率仍为零。 -/
def ResultStatement
    (Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3)))
    (κ : ℝ) (μ : FRENKEL2.Dipole)
    (Γ₁ Γ₂ : HTVIB.Environment) (Q : ℝ) : Prop :=
  FRENKEL2.ParallelSelection μ ∧
  FRENKEL2.ParallelRadiativeSelection κ μ ∧
  Mminus.IsCondonDark ∧
  Mminus.radiativeRate 0 = FRENKEL2.radiativeRate κ (FRENKEL2.muMinus μ μ) ∧
  Mminus.radiativeRate 0 = 0 ∧
  FRENKEL2.radiativeRate κ (FRENKEL2.muMinus μ μ) = 0 ∧
  Mplus.radiativeRate 0 = FRENKEL2.radiativeRate κ (FRENKEL2.muPlus μ μ) ∧
  Mplus.radiativeRate 0 = 2 * FRENKEL2.monomerRate κ μ ∧
  (0 < FRENKEL2.dipoleNormSq μ →
      0 < FRENKEL2.radiativeRate κ (FRENKEL2.muPlus μ μ)) ∧
  Mminus.radiativeRate Q = κ * ‖Mminus.b‖ ^ 2 * Q ^ 2 ∧
  (Q ≠ 0 → Mminus.b ≠ 0 → 0 < Mminus.radiativeRate Q) ∧
  (Γ₁.mean = 0 →
      ∫ q, Mminus.radiativeRate q ∂Γ₁.μ =
        κ * ‖Mminus.b‖ ^ 2 * Γ₁.variance) ∧
  (Γ₁.mean = 0 → Γ₂.mean = 0 → Mminus.b ≠ 0 →
      Γ₁.variance ≠ Γ₂.variance →
      ∫ q, Mminus.radiativeRate q ∂Γ₁.μ ≠
        ∫ q, Mminus.radiativeRate q ∂Γ₂.μ) ∧
  (Γ₁.mean = 0 → 0 < Γ₁.variance → Mminus.b ≠ 0 →
      FRENKEL2.radiativeRate κ (FRENKEL2.muMinus μ μ) = 0 ∧
        0 < ∫ q, Mminus.radiativeRate q ∂Γ₁.μ)

end ChemRelation
