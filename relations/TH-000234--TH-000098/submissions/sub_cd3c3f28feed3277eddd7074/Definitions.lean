/-
  ChemLean relation — TH-000234 (Restriction of Intramolecular Motion by
  Accessible-Configuration Confinement) vs TH-000098 (Fluorescence Anisotropy
  and Perrin Rotational-Diffusion Relation).

  Bridge layer / 桥接层.

  [English] The left theory TH-000234 supplies a hard-confinement model
  `RIMCONF.ConfinementModel Q` with free energy `F`, reference `FR`, accessible
  domains `Dagg ⊆ Dsol`, funnel `C`, extended barrier
  `B(D) = inf_{q ∈ D ∩ C} (F q - FR)` and Arrhenius-type rate
  `k(D) = A exp(-B(D)/(kB T))`, with `k(D) = 0` when `B(D) = +∞`.  The right
  theory TH-000098 supplies a spherical rotor with fundamental anisotropy
  `r0`, rotational correlation time `θ > 0`, fluorescence lifetime `τ > 0`,
  and the intensity-weighted Perrin relation
  `r̄ = r0 θ / (τ + θ) = r0 / (1 + τ/θ)`.  The right theory has no explicit
  radiative or nonradiative rate and the left theory has no radiative rate.

  The bridge below introduces one homogeneous radiative rate `kr > 0` and
  identifies the right-hand lifetime with the inverse total decay rate of the
  composite two-channel model, `τ = (kr + k(D))⁻¹`.  Thus the left-hand
  nonradiative funnel rate is the part of `1/τ` not supplied by `kr`.  The
  bridge is an explicit hypothesis, not a consequence of either accepted
  artifact.  The right-hand observation parameters `(kr, θ, r0, I0)` are held
  common across the two domains, so aggregation changes only the accessible
  domain and hence the left-hand rate.  The composed observable
  `anisotropyOf M A kB T kr θ r0 I0 D` is the right-hand steady anisotropy
  evaluated at the composite lifetime.

  [中文] 左工件 TH-000234 给出硬约束模型 `RIMCONF.ConfinementModel Q`：自由能
  `F`、参考 `FR`、可达域 `Dagg ⊆ Dsol`、漏斗 `C`、扩展势垒
  `B(D) = inf_{q ∈ D ∩ C} (F q - FR)` 以及 Arrhenius 型速率
  `k(D) = A exp(-B(D)/(kB T))`，当 `B(D) = +∞` 时 `k(D) = 0`。右工件 TH-000098
  给出球形转子：基本各向异性 `r0`、转动相关时间 `θ > 0`、荧光寿命 `τ > 0`，
  以及强度加权 Perrin 关系 `r̄ = r0 θ / (τ + θ) = r0 / (1 + τ/θ)`。右工件没有
  显式辐射/非辐射速率，左工件没有辐射速率。

  下方桥引入一个均质辐射速率 `kr > 0`，并把右工件寿命认同为复合双通道模型的
  总衰减速率倒数 `τ = (kr + k(D))⁻¹`。因此左工件的非辐射漏斗速率是 `1/τ` 中
  不由 `kr` 提供的部分。该桥是显式假设，不由任一方已接受工件推出。右工件
  观测参数 `(kr, θ, r0, I0)` 在两个域之间保持不变，因此聚集只改变可达域进而
  改变左工件速率。复合可观测量 `anisotropyOf M A kB T kr θ r0 I0 D` 是在复合
  寿命处求值的右工件稳态各向异性。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- **Composite total decay rate.**  The homogeneous radiative rate `kr` plus
    the left-hand nonradiative funnel rate `k(D) = RIMCONF.domainRate M A kB T D`.

    **复合总衰减速率。** 均质辐射速率 `kr` 加上左工件非辐射漏斗速率
    `k(D) = RIMCONF.domainRate M A kB T D`。 -/
def totalRate {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T kr : ℝ) (D : Set Q) : ℝ :=
  kr + RIMCONF.domainRate M A kB T D

/-- **Composite lifetime.**  The inverse total decay rate
    `τ(D) = (kr + k(D))⁻¹`.

    **复合寿命。** 总衰减速率的倒数 `τ(D) = (kr + k(D))⁻¹`。 -/
def lifetimeOf {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T kr : ℝ) (D : Set Q) : ℝ :=
  (totalRate M A kB T kr D)⁻¹

/-- **Lifetime bridge premise.**  The right-hand fluorescence lifetime `τ`
    equals the inverse total decay rate of the composite two-channel model.
    This is an explicit hypothesis of the relation, not a theorem of either
    accepted artifact.

    **寿命桥前提。** 右工件荧光寿命 `τ` 等于复合双通道模型总衰减速率的倒数。
    这是本关系的显式假设，不由任一方已接受工件推出。 -/
def LifetimeBridge {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T kr : ℝ) (D : Set Q) (τ : ℝ) : Prop :=
  τ = lifetimeOf M A kB T kr D

/-- **Shared right-hand observation parameters.**  The radiative rate `kr > 0`,
    rotational correlation time `θ > 0`, and initial fluorescence intensity
    `I0 ≠ 0` are common to the aggregate and solution evaluations.  The same
    variables are passed to both domain evaluations in `ChemRelation.Result`;
    the fundamental anisotropy `r0` is likewise a single common variable (its
    sign is analyzed inside the theorem).

    **共享的右工件观测参数。** 辐射速率 `kr > 0`、转动相关时间 `θ > 0` 与初始
    荧光强度 `I0 ≠ 0` 在聚集体与溶液求值中相同；`ChemRelation.Result` 把同一组
    变量同时传入两个域；基本各向异性 `r0` 同样是单个公共变量（其符号在定理内
    部分情况讨论）。 -/
def SharedRotor (kr θ I0 : ℝ) : Prop :=
  0 < kr ∧ 0 < θ ∧ I0 ≠ 0

/-- **Composed observable (symbol mapping).**  The right-hand steady-state
    anisotropy evaluated at the composite lifetime `τ(D)`:
    `r̄(D) = ANISO.steadyAnisotropy I0 (lifetimeOf ... D) r0 θ`.

    **复合可观测量（符号映射）。** 在复合寿命 `τ(D)` 处求值的右工件稳态各向
    异性：`r̄(D) = ANISO.steadyAnisotropy I0 (lifetimeOf ... D) r0 θ`。 -/
noncomputable def anisotropyOf {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T kr θ r0 I0 : ℝ) (D : Set Q) : ℝ :=
  ANISO.steadyAnisotropy I0 (lifetimeOf M A kB T kr D) r0 θ

/-- **Bridge premise bundle.**  The left rate parameters, the shared right-hand
    observation parameters, and the two lifetime-bridge equalities.  This
    predicate names the full explicit bridge used by `ChemRelation.Result`;
    `r0` is an observation parameter analyzed separately by its sign.

    **桥前提束。** 左工件速率参数、共享的右工件观测参数，以及两个寿命桥等式。
    该谓词命名 `ChemRelation.Result` 使用的完整显式桥；`r0` 是单独按符号分析的
    观测参数。 -/
def bridgePremise {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T kr θ I0 τsol τagg : ℝ) : Prop :=
  0 < A ∧ 0 < kB ∧ 0 < T ∧ SharedRotor kr θ I0 ∧
    LifetimeBridge M A kB T kr M.Dsol τsol ∧
    LifetimeBridge M A kB T kr M.Dagg τagg

/-- **Unit/reference convention record** for the composite model.  Energies
    are carried by `F`, `FR` and `B(D)`; rates by `k(D)`, `kr`, `A`; times by
    `τ`, `θ`; `r0` and `r̄` are dimensionless.  No additional thermodynamic
    standard state is introduced beyond the left `FR`.

    **复合模型的单位/参考态约定。** `F`、`FR`、`B(D)` 取能量；`k(D)`、`kr`、
    `A` 取速率；`τ`、`θ` 取时间；`r0` 与 `r̄` 无量纲。除左工件 `FR` 外不引入
    额外热力学标准态。 -/
def compositeConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "B(D), k(D), kr, tau, theta, r0, rbar"
  unit := "B(D), F, FR are energies; k(D), kr, A are inverse-time rates; tau, theta are times (seconds); r0 and rbar are dimensionless"
  reference := "common reactant reference FR of the left confinement model; the right anisotropy reference is r0 set by the dipole angle beta"

end

end ChemRelation
