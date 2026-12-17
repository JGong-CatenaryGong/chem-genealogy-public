/-
  Bridge definitions for the relation between

    TH-000234 (RIMCONF): Restriction of Intramolecular Motion by
      Accessible-Configuration Confinement, and
    TH-000235 (CISEAM): Conical-Intersection Seam Accessibility in a
      Compact Confined Domain.

  Candidate interface alignment.  RIMCONF is parametrised by a free-energy
  function `F`, a selected nonradiative funnel `C` and a reactant reference
  `FR`.  CISEAM supplies a two-level Hamiltonian whose adiabatic gap is
  `ΔE = CISEAM.gap a b d` and whose conical-intersection seam is
  `C = CISEAM.seam a b d`.  The bridge below is the explicit identification

      F := ΔE,   C := seam,   FR := 0,

  with the right-hand compact confined domain `D` instantiated as the
  left-hand `Dsol`.  `SeamBridge` records the three identifications as explicit
  fields, so the main theorem `ChemRelation.Result` is conditional on them.
  `canonicalSeamBridge` constructs the bridge for arbitrary two-level data,
  which shows that the bridge is satisfiable and is also the symbol mapping
  used by the relation.

  候选接口对齐。RIMCONF 以自由能 `F`、选定非辐射漏斗 `C` 与反应物参考
  `FR` 为参数；CISEAM 给出二态 Hamilton 量，其绝热能隙
  `ΔE = CISEAM.gap a b d`，锥形交叉缝 `C = CISEAM.seam a b d`。下述
  桥接即显式识别 `F := ΔE`、`C := seam`、`FR := 0`，并把右侧紧致约束域
  `D` 取为左侧可达域 `Dsol`。`SeamBridge` 把三个识别记录为显式字段，故
  主定理 `ChemRelation.Result` 以这些字段为条件。`canonicalSeamBridge`
  对任意二态数据构造该桥，表明桥接可满足，同时充当本关系的符号映射。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

open Classical

variable {Q : Type*} [TopologicalSpace Q]

/-- The hard-confinement model obtained from a two-level Hamiltonian by
identifying the free-energy function with the adiabatic gap
`CISEAM.gap a b d`, the selected nonradiative funnel with the CI seam
`CISEAM.seam a b d`, and the reactant reference with `0`.

  由二态 Hamilton 量得到的硬约束模型：自由能取绝热能隙
  `CISEAM.gap a b d`，选定非辐射漏斗取 CI 缝 `CISEAM.seam a b d`，反应物
  参考取 `0`。 -/
def seamModel (a b d : Q → ℝ) (Dsol Dagg : Set Q) (hsub : Dagg ⊆ Dsol)
    (coordinate : RIMCONF.MotionCoordinate) : RIMCONF.ConfinementModel Q where
  coordinate := coordinate
  F := CISEAM.gap a b d
  FR := 0
  Dsol := Dsol
  Dagg := Dagg
  C := CISEAM.seam a b d
  Dagg_subset_Dsol := hsub
  energy_ge_reference := fun _ _ => Real.sqrt_nonneg _

/-- **Explicit bridge premise.**  A RIMCONF hard-confinement model whose
selected funnel is the CISEAM conical-intersection seam, whose free-energy
function is the adiabatic gap, and whose reactant reference is zero.  The three
fields are the bridge hypotheses of `ChemRelation.Result` (BP1, BP2, BP3).

  **显式桥前提。** RIMCONF 硬约束模型，其选定漏斗为 CISEAM 锥形交叉缝、
  自由能函数为绝热能隙、反应物参考为零。三个字段即 `ChemRelation.Result`
  的桥假设（BP1、BP2、BP3）。 -/
structure SeamBridge (a b d : Q → ℝ) where
  /-- The left-hand hard-confinement model. -/
  model : RIMCONF.ConfinementModel Q
  /-- BP1: the selected nonradiative funnel is the CI seam. -/
  funnel_eq : model.C = CISEAM.seam a b d
  /-- BP2: the free-energy function is the adiabatic gap. -/
  energy_eq : model.F = CISEAM.gap a b d
  /-- BP3: the common reactant reference is zero. -/
  reference_eq : model.FR = 0

/-- Canonical bridge for arbitrary two-level data and domain inclusion
`Dagg ⊆ Dsol`: take the RIMCONF model `seamModel a b d Dsol Dagg hsub`.
The three bridge fields hold definitionally, so the bridge is satisfiable and
is the explicit symbol mapping used by this relation.

  对任意二态数据与域包含 `Dagg ⊆ Dsol` 构造的典范桥：取
  `seamModel a b d Dsol Dagg hsub`。三个桥字段按定义成立，因此桥接可满足，
  并作为本关系的显式符号映射。 -/
def canonicalSeamBridge (a b d : Q → ℝ) (Dsol Dagg : Set Q)
    (hsub : Dagg ⊆ Dsol) (coordinate : RIMCONF.MotionCoordinate) :
    SeamBridge a b d where
  model := seamModel a b d Dsol Dagg hsub coordinate
  funnel_eq := rfl
  energy_eq := rfl
  reference_eq := rfl

end ChemRelation
