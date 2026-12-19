/-
  Relation bridge layer: TH-000235 (v1, Conical-Intersection Seam Accessibility
  in a Compact Confined Domain) and TH-000252 (v1, Aggregation Structure to
  Accessible-Configuration Confinement).

  The relation is studied in the shared model class where

  * the right-hand selected funnel `C` is the left-hand two-level CI seam
    `CISEAM.seam a b d`;
  * the left-hand confined domain `D` is the right-hand solution accessible
    sublevel domain `ChemLean.AIES.accessibleDomain F0 U_sol E`.

  These are explicit bridge hypotheses, not physical identifications supplied by
  either card.  The common nuclear-coordinate carrier `Q` is equipped with the
  left-hand topology so that continuity and compactness are available; the
  right-hand interface itself assumes no topology.

  关系桥接层：TH-000235 与 TH-000252。关系在共享模型类中研究：右侧漏斗 `C` 等于
  左侧锥形交叉缝，左侧紧致约束域 `D` 等于右侧溶液可达子能级域。它们是显式桥前提，
  不是任一理论卡给出的物理识别。
-/

import Proofs.LeftInterface
import Proofs.RightInterface
import ChemLean.Kernel.Units

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-- Bridge B3: the left-hand confined domain `D` is identified with the
right-hand solution accessible sublevel domain at the cutoff `E`. -/
def DomainIdentification {Q : Type*} (D : Set Q)
    (F0 U : ChemLean.AIES.Potential Q) (E : ℝ) : Prop :=
  D = ChemLean.AIES.accessibleDomain F0 U E

/-- Bridge B4: the right-hand selected funnel `C` is identified with the
left-hand two-level conical-intersection seam `CISEAM.seam a b d`. -/
def FunnelIdentification {Q : Type*} (C : Set Q) (a b d : Q → ℝ) : Prop :=
  C = CISEAM.seam a b d

/-- Shared unit and reference convention of the relation (bridge B2).  Left
energies `a,b,d,ΔE` and right energies `F0,U_sol,U_agg,F_s,E,F_R,B_s(E)` are all
represented as real numbers in one common energy unit; no numerical unit
conversion and no additional thermodynamic standard state are introduced. -/
def relationConvention : QuantityConvention :=
  { symbol := "Q; a, b, d, ΔE; F0, U_sol, U_agg, F_s, E, F_R, B_s(E)"
    unit := "one common energy unit for a, b, d, ΔE, F0, U_sol, U_agg, F_s, E, F_R and B_s(E); nuclear coordinates take values in Q"
    reference := "static CI seam CISEAM.seam a b d and right accessible sublevel domain ChemLean.AIES.accessibleDomain; common reactant reference F_R; no additional reference state" }

end

end ChemRelation
