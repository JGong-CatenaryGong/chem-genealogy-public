/-
  ChemRelation — relation between TH-000252 (Aggregation Structure to
  Accessible-Configuration Confinement) and TH-000085 (Molecular-Mechanics
  Force Field).

  Bridge layer / 桥接层.

  The left artifact (ChemLean.AIES) works with an arbitrary nuclear-configuration
  space `Q` and an ordered pair of environment-dependent confinement potentials
  `U_sol ≤ U_agg` on top of a common base potential `F0`: `F_s = F0 + U_s`,
  accessible sublevel domains `D_s(E) = {q | F_s(q) ≤ E}`, and the extended
  barrier `B_s(E) = inf_{q ∈ D_s(E) ∩ C} (F_s(q) - F_R)`.  Its theorems are
  order-theoretic: pointwise potential order implies sublevel inclusion and
  barrier monotonicity.

  The right artifact (MM) works with a concrete finite classical atomistic
  system: a force field `ff : MM.ForceField ι` and the total steric energy
  `MM.stericEnergy ff : MM.Pos ι → ℝ` on nuclear configurations
  `MM.Pos ι = ι → EuclideanSpace ℝ (Fin 3)`, together with the minimization /
  equilibrium theorems (`MM.isGlobalMin_stericEnergy`,
  `MM.minimization_gives_equilibrium_geometry`).

  The composition instantiated here takes the right-hand steric energy as the
  left-hand base potential (`ChemRelation.mmPotential ff = MM.stericEnergy ff`
  on `Q := MM.Pos ι`), identifies the solution-environment potential with zero
  (`ChemRelation.zeroPotential`), and takes the aggregate-environment potential
  to be an externally supplied pointwise nonnegative potential `U_agg`
  (`ChemRelation.bridgePremise`: `U_sol = 0` and `0 ≤ U_agg`).  Under this
  bridge the left monotonicity theorems apply to the MM energy landscape; the
  right global-minimization theorem supplies a configuration `x` that meets
  both accessible sublevel domains, discharges the finiteness hypotheses of the
  left barrier theorem, and pins both barrier values to `V(x) - F_R`.

  左工件（ChemLean.AIES）在任意核构型空间 `Q` 上处理有序环境约束势
  `U_sol ≤ U_agg` 与共同基础势 `F0`（`F_s = F0 + U_s`），定义可达子能级域
  `D_s(E) = {q | F_s(q) ≤ E}` 与扩展势垒
  `B_s(E) = inf_{q ∈ D_s(E) ∩ C} (F_s(q) - F_R)`；其定理是纯序论性的：逐点
  势能排序推出子能级域包含与势垒单调性。

  右工件（MM）处理具体有限经典原子体系：力场 `ff : MM.ForceField ι` 与核构型
  `MM.Pos ι = ι → EuclideanSpace ℝ (Fin 3)` 上的总位阻能
  `MM.stericEnergy ff : MM.Pos ι → ℝ`，以及极小化/平衡几何定理
  （`MM.isGlobalMin_stericEnergy`、`MM.minimization_gives_equilibrium_geometry`）。

  本组合把右工位阻能取作左工件基础势
  （`mmPotential ff = MM.stericEnergy ff`，`Q := MM.Pos ι`），把溶液环境势
  识别为零（`zeroPotential`），把聚集环境势取为外部给定的逐点非负势
  `U_agg`（`bridgePremise`：`U_sol = 0` 且 `0 ≤ U_agg`）。在该桥下左工件
  的单调性定理适用于 MM 能量景观；右工件全局极小定理给出同时属于两个可达
  子能级域的构型 `x`，消去左工件势垒定理的有限性假设，并把两个势垒值钉在
  `V(x) - F_R`。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

/-- Unit/coordinate convention for the relation: the left base potential `F0`
and confinement potentials `U_sol, U_agg`, the right steric energy `V`, the
energy cutoff `E`, the reference `F_R` and the barriers all use one common
energy unit; MM positions use the right interface's Cartesian/Å convention and
no numerical conversion or rescaling is introduced.  No additional
thermodynamic standard state is introduced (both sides work with differences
relative to `F_R`).

关系单位/坐标约定：左工件基础势 `F0` 与约束势 `U_sol, U_agg`、右工位阻能
`V`、能量截断 `E`、参考 `F_R` 与势垒取同一共同能量单位；MM 位置沿用右工件
的笛卡尔坐标（Å）约定，不引入任何数值换算或缩放。不引入额外热力学标准态
（两侧均相对于 `F_R` 取能量差）。 -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "Q ↔ MM.Pos ι, F0 ↔ MM.stericEnergy ff, F_s ↔ V + U_s, E, F_R, C, D_s(E), B_s(E)"
  unit := "one common energy unit for F0, U_sol, U_agg, V, E, F_R and B_s(E); MM positions in the right interface's Cartesian/Å convention; no numerical conversion"
  reference := "right-hand nuclear configuration space MM.Pos ι with steric energy V = MM.stericEnergy ff; solution confinement potential identified with zero; no additional thermodynamic standard state"

/-- **Base-potential symbol mapping.**  The right-hand molecular-mechanics
steric energy `MM.stericEnergy ff : MM.Pos ι → ℝ` viewed as a left-hand
`ChemLean.AIES.Potential (MM.Pos ι)`.  This is a definition, not a new
hypothesis: `mmPotential_apply` is proved by `rfl`.

基础势符号映射：把右工件分子力学位阻能 `MM.stericEnergy ff : MM.Pos ι → ℝ`
看作左工件的 `ChemLean.AIES.Potential (MM.Pos ι)`。这是定义而非额外假设：
`mmPotential_apply` 由 `rfl` 证出。 -/
def mmPotential {ι : Type*} (ff : MM.ForceField ι) :
    ChemLean.AIES.Potential (MM.Pos ι) :=
  MM.stericEnergy ff

/-- Pointwise value of `mmPotential`. 点值恒等式。 -/
@[simp] lemma mmPotential_apply {ι : Type*} (ff : MM.ForceField ι)
    (q : MM.Pos ι) : mmPotential ff q = MM.stericEnergy ff q := rfl

/-- The zero confinement potential on the right-hand configuration space,
identified with the left-hand solution-environment potential.

右工件构型空间上的零约束势，识别为左工件的溶液环境势。 -/
def zeroPotential {ι : Type*} : ChemLean.AIES.Potential (MM.Pos ι) :=
  fun _ => 0

/-- Solution effective potential in the composition: `F_sol = V + 0`.

组合中的溶液有效势：`F_sol = V + 0`。 -/
def mmSolPotential {ι : Type*} (ff : MM.ForceField ι) :
    ChemLean.AIES.Potential (MM.Pos ι) :=
  ChemLean.AIES.effectivePotential (mmPotential ff) zeroPotential

/-- Aggregate effective potential in the composition: `F_agg = V + U_agg`.

组合中的聚集有效势：`F_agg = V + U_agg`。 -/
def mmAggPotential {ι : Type*} (ff : MM.ForceField ι)
    (U_agg : ChemLean.AIES.Potential (MM.Pos ι)) :
    ChemLean.AIES.Potential (MM.Pos ι) :=
  ChemLean.AIES.effectivePotential (mmPotential ff) U_agg

lemma mmSolPotential_eq {ι : Type*} (ff : MM.ForceField ι) :
    mmSolPotential ff = mmPotential ff := by
  funext q
  simp [mmSolPotential, ChemLean.AIES.effectivePotential, zeroPotential]

/-- **Explicit bridge premise.**  The left solution-environment confinement
potential `U_sol` is identified with the zero potential on the right-hand
configuration space, and the left aggregate-environment confinement potential
`U_agg` is an externally supplied potential pointwise nonnegative on
`MM.Pos ι`.  In the left model this yields `U_sol ≤ U_agg`; the right MM
interface contains no environment potential, so the existence and
nonnegativity of `U_agg` is kept as the explicit hypothesis `hbridge` of
`ChemRelation.Result`.

**显式桥前提。** 左工件溶液环境约束势 `U_sol` 识别为右工件构型空间上的零
势，左工件聚集环境约束势 `U_agg` 为外部给定的逐点非负势。在左模型中得到
`U_sol ≤ U_agg`；右工件 MM 接口自身不含环境势，因此 `U_agg` 的存在性与
非负性作为 `ChemRelation.Result` 的显式假设 `hbridge` 保留。 -/
def bridgePremise {ι : Type*} (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι)) :
    Prop :=
  U_sol = zeroPotential ∧ (∀ q : MM.Pos ι, 0 ≤ U_agg q)

/-- Unpacking lemma: the bridge identifies `U_sol` with the zero potential.
桥前提解包引理：桥把 `U_sol` 识别为零势。 -/
theorem bridgePremise_U_sol {ι : Type*}
    {U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι)}
    (h : bridgePremise U_sol U_agg) : U_sol = zeroPotential :=
  h.1

/-- Unpacking lemma: the bridge makes `U_agg` pointwise nonnegative.
桥前提解包引理：桥使 `U_agg` 逐点非负。 -/
theorem bridgePremise_nonneg {ι : Type*}
    {U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι)}
    (h : bridgePremise U_sol U_agg) : ∀ q : MM.Pos ι, 0 ≤ U_agg q :=
  h.2

/-- Unpacking lemma: the bridge implies the left order `U_sol ≤ U_agg`.
桥前提解包引理：桥推出左工件排序 `U_sol ≤ U_agg`。 -/
theorem bridgePremise_ordered {ι : Type*}
    {U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι)}
    (h : bridgePremise U_sol U_agg) :
    ∀ q : MM.Pos ι, U_sol q ≤ U_agg q := by
  intro q
  rw [bridgePremise_U_sol h]
  exact h.2 q

/-- The right-hand termwise minimization hypotheses of
`MM.isGlobalMin_stericEnergy`: every bond is at its reference length, every
angle at its reference angle, every torsion at the phase minimum
`cos(nφ − γ) = −1`, every allowed nonbonded pair at its Lennard-Jones well
depth `−B²/(4A)`, and every allowed pair has like-signed (or zero) charges.

右工件 `MM.isGlobalMin_stericEnergy` 的逐项极小假设：每根键处于参考键长、
每个键角处于参考角、每个扭转处于相位极小 `cos(nφ − γ) = −1`、每个允许非键对
处于 LJ 井底 `−B²/(4A)`，且每个允许对电荷同号（或为零）。 -/
def IsTermwiseMinimized {ι : Type*} (ff : MM.ForceField ι) (x : MM.Pos ι) : Prop :=
  (∀ b ∈ ff.bonds, dist (x b.1) (x b.2) = ff.bondR0 b) ∧
  (∀ a ∈ ff.angles, MM.bondAngle x a = ff.angleT0 a) ∧
  (∀ t ∈ ff.torsions,
    Real.cos ((ff.period t : ℝ) * MM.torsionAngle x t - ff.phase t) = -1) ∧
  (∀ p ∈ ff.nonbonded,
    MM.nonbondedPairEnergy ff x p = -((ff.ljB p) ^ 2 / (4 * ff.ljA p))) ∧
  (∀ p ∈ ff.nonbonded, 0 ≤ ff.q p.1 * ff.q p.2)

/-- Coordinate-slice differentiability hypothesis at `x`, as carried by the
right equilibrium theorem (`MM.minimization_gives_equilibrium_geometry`).

右工件平衡定理 `MM.minimization_gives_equilibrium_geometry` 所带的 `x` 处
坐标切片可导性假设。 -/
def SliceDifferentiable {ι : Type*} [DecidableEq ι]
    (ff : MM.ForceField ι) (x : MM.Pos ι) : Prop :=
  ∀ (i : ι) (c : Fin 3),
    DifferentiableAt ℝ (fun t => MM.stericEnergy ff (MM.updateCoord x i c t)) ((x i) c)

/-- **Primary relation statement.**  Conditional composition between
TH-000252 (Aggregation Structure to Accessible-Configuration Confinement) and
TH-000085 (Molecular-Mechanics Force Field), under the explicit bridge premise
`bridgePremise U_sol U_agg` (solution confinement `U_sol = 0`, aggregate
confinement `U_agg ≥ 0`), with the left base potential instantiated as the
right steric energy `mmPotential ff = MM.stericEnergy ff` on
`Q = MM.Pos ι`:

1. left pointwise effective-potential order on the MM landscape:
   `F_sol = V + U_sol ≤ V + U_agg = F_agg`;
2. accessible sublevel-domain inclusion on the MM configuration space:
   `D_agg(E) ⊆ D_sol(E)`;
3. barrier monotonicity for any funnel `C`, cutoff `E` and reference `F_R`,
   under the left finiteness hypotheses;
4. when `x` is a global minimizer of the steric energy with `x ∈ C`,
   `U_sol(x) = U_agg(x) = 0` and `V(x) ≤ E`, then `x` lies in both accessible
   domains, both `BarrierFinite` conditions hold, and both barriers equal the
   minimized steric energy shift `V(x) - F_R`;
5. `x` is a right-hand equilibrium geometry (`MM.IsEquilibriumGeometry`).

**主关系陈述。** 在显式桥前提 `bridgePremise U_sol U_agg`（溶液约束
`U_sol = 0`、聚集约束 `U_agg ≥ 0`）下，把左工件基础势实例化为右工位阻能
`mmPotential ff = MM.stericEnergy ff`（定义域 `Q = MM.Pos ι`），得到
TH-000252 与 TH-000085 的条件组合：

1. MM 能量景观上的左工件逐点有效势排序：
   `F_sol = V + U_sol ≤ V + U_agg = F_agg`；
2. MM 构型空间上的可达子能级域包含：`D_agg(E) ⊆ D_sol(E)`；
3. 对任意漏斗 `C`、截断 `E` 与参考 `F_R`，在左工件有限性假设下的势垒单调性；
4. 当 `x` 是位阻能的全局极小点且 `x ∈ C`、`U_sol(x) = U_agg(x) = 0`、
   `V(x) ≤ E` 时，`x` 同时属于两个可达域，两个 `BarrierFinite` 条件成立，
   且两个势垒都等于极小位阻能的平移 `V(x) - F_R`；
5. `x` 是右工件平衡几何构型 `MM.IsEquilibriumGeometry`。 -/
def ResultStatement {ι : Type*} [DecidableEq ι]
    (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (x : MM.Pos ι) (C : Set (MM.Pos ι)) (E F_R : ℝ) : Prop :=
  (∀ q : MM.Pos ι,
      ChemLean.AIES.effectivePotential (mmPotential ff) U_sol q ≤
        ChemLean.AIES.effectivePotential (mmPotential ff) U_agg q) ∧
  (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E ⊆
      ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) ∧
  (ChemLean.AIES.BarrierFinite
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C →
    ChemLean.AIES.BarrierFinite
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C →
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C ≤
      ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C) ∧
  ((∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y) →
    x ∈ C → U_sol x = 0 → U_agg x = 0 → MM.stericEnergy ff x ≤ E →
      x ∈ ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E ∧
      x ∈ ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E ∧
      ChemLean.AIES.BarrierFinite
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C ∧
      ChemLean.AIES.BarrierFinite
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C ∧
      ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C =
          ((MM.stericEnergy ff x - F_R : ℝ) : WithTop ℝ) ∧
      ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C =
          ((MM.stericEnergy ff x - F_R : ℝ) : WithTop ℝ)) ∧
  MM.IsEquilibriumGeometry ff x

end ChemRelation
