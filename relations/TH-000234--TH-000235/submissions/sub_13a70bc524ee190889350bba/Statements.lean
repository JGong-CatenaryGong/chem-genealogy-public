/-
  Main declaration for the relation between TH-000234 (RIMCONF) and
  TH-000235 (CISEAM).

  The result proved here is a **conditional composition** in an explicit
  candidate space.  The candidate space consists of a topological nuclear
  configuration space `Q`, a compact confined domain `D`, continuous two-level
  coefficients `a,b,d`, and a RIMCONF hard-confinement model `M` together with
  the bridge fields

      M.C = seam a b d,   M.F = gap a b d,   M.FR = 0.

  Under these bridge premises the two accepted artifacts combine as follows.

  1. RIMCONF's extended barrier is `+∞` exactly when the compact domain avoids
     the CI seam (equivalently, when `ΔE` has no zero in `D`).
  2. If the compact domain avoids the seam, CISEAM's compactness theorem yields
     a strictly positive uniform lower bound `ε` on `ΔE`; this realizes the
     left-hand `+∞` barrier convention by an actual gap lower bound and forces
     the RIMCONF Arrhenius rate to vanish.
  3. If the domain meets the seam, CISEAM's static accessibility theorem yields
     a zero-gap point, and the RIMCONF barrier computed from `ΔE` equals `0`.
  4. The RIMCONF rate inequality `k(Dagg) ≤ k(Dsol)` and barrier monotonicity
     apply to the seam-defined model.
  5. RIMCONF's path-obstruction theorem transfers to `CISEAM.ConfinedPath`
     paths on `[0,1]`.

  Neither theory is claimed to imply the other unconditionally: the relation is
  conditional on the bridge fields, and the physical identification of the
  Arrhenius rate with a real nonradiative decay rate remains open (BP5).

  本文件给出 TH-000234 与 TH-000235 关系的主声明与具体见证。此处证明的是
  显式候选空间内的**条件组合**：候选空间由带拓扑的核构型空间 `Q`、紧致
  约束域 `D`、连续二态系数 `a,b,d`，以及带桥字段 `M.C = seam`、
  `M.F = gap`、`M.FR = 0` 的 RIMCONF 硬约束模型 `M` 组成。在该桥前提下：
  (1) 左侧扩展势垒为 `+∞` 恰等价于紧致域避开 CI 缝；
  (2) 避开缝时，右侧紧致性定理给出 `ΔE` 的一致正下界 `ε`，把左侧 `+∞`
  约定实现为真实能隙下界，并使 RIMCONF 速率消失；
  (3) 域与缝相交时，右侧静态可达性定理给出零能隙点，而由 `ΔE` 计算的
  RIMCONF 势垒为 `0`；
  (4) 左侧速率不等式与势垒单调性适用于缝模型；
  (5) 左侧路径阻断定理经夹紧延拓传递到右侧 `[0,1]` 路径。
  本关系不声称两理论无条件互相蕴含：结论以桥字段为条件，且把 Arrhenius
  速率识别为真实非辐射衰减率的物理桥保持开放（BP5）。
-/
import Proofs

namespace ChemRelation

noncomputable section

/-- **Main declaration: conditional composition of RIMCONF (TH-000234) and
CISEAM (TH-000235) under the explicit seam bridge.**

Let `Q` be a topological nuclear-configuration space, `a,b,d : Q → ℝ` be
continuous coefficients with adiabatic gap `ΔE = CISEAM.gap a b d` and CI seam
`C = CISEAM.seam a b d`, and let `B : ChemRelation.SeamBridge a b d` package a
RIMCONF hard-confinement model whose funnel is `C`, whose free energy is `ΔE`,
and whose reactant reference is `0`.  Assume the left-hand solution domain
`B.model.Dsol` is compact and `A,kB,T > 0`.  Then:

1. `B.model.Dsol ∩ C = ∅ ↔ B(Dsol) = +∞`;
2. if `Dsol ∩ C = ∅`, then `ΔE ≥ ε > 0` uniformly on `Dsol`, the barrier is
   `+∞`, and `k(Dsol) = 0`;
3. if `Dsol ∩ C` is nonempty, then `B(Dsol) = 0` and some point of `Dsol` has
   `ΔE = 0`;
4. `k(Dagg) ≤ k(Dsol)` (RIMCONF rate inequality for the seam model);
5. if `Dsol ∩ C = ∅`, then no `CISEAM.ConfinedPath` in `Dsol` meets `C`;
6. if `Dagg ∩ C` is nonempty, then `B(Dsol) ≤ B(Dagg)`.

  **主声明：在显式缝桥下 RIMCONF（TH-000234）与 CISEAM（TH-000235）的条件
  组合。** 设 `Q` 为带拓扑的核构型空间，`a,b,d : Q → ℝ` 连续，绝热能隙
  `ΔE = CISEAM.gap a b d`，CI 缝 `C = CISEAM.seam a b d`；设
  `B : ChemRelation.SeamBridge a b d` 给出一个 RIMCONF 硬约束模型，其漏斗
  为 `C`、自由能为 `ΔE`、反应物参考为 `0`。假设左侧解可达域
  `B.model.Dsol` 紧致且 `A,kB,T > 0`。则上述六条结论成立。 -/
theorem Result
    {Q : Type*} [TopologicalSpace Q]
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (B : SeamBridge a b d) (hcompact : IsCompact B.model.Dsol)
    {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    (B.model.Dsol ∩ CISEAM.seam a b d = ∅ ↔
      RIMCONF.domainBarrier B.model B.model.Dsol = ⊤) ∧
    (B.model.Dsol ∩ CISEAM.seam a b d = ∅ →
      (∃ ε > 0, ∀ q ∈ B.model.Dsol, ε ≤ CISEAM.gap a b d q) ∧
      RIMCONF.domainBarrier B.model B.model.Dsol = ⊤ ∧
      RIMCONF.domainRate B.model A kB T B.model.Dsol = 0) ∧
    ((B.model.Dsol ∩ CISEAM.seam a b d).Nonempty →
      RIMCONF.domainBarrier B.model B.model.Dsol = ((0 : ℝ) : WithTop ℝ) ∧
      (∃ q ∈ B.model.Dsol, CISEAM.gap a b d q = 0)) ∧
    (RIMCONF.domainRate B.model A kB T B.model.Dagg ≤
      RIMCONF.domainRate B.model A kB T B.model.Dsol) ∧
    (B.model.Dsol ∩ CISEAM.seam a b d = ∅ →
      ∀ γ : CISEAM.ConfinedPath B.model.Dsol,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ CISEAM.seam a b d) ∧
    ((B.model.Dagg ∩ CISEAM.seam a b d).Nonempty →
      RIMCONF.domainBarrier B.model B.model.Dsol ≤
        RIMCONF.domainBarrier B.model B.model.Dagg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact domainBarrier_eq_top_iff_seam_disjoint B (D := B.model.Dsol)
      (fun _ hx => hx)
  · intro hdisj
    have htop : RIMCONF.domainBarrier B.model B.model.Dsol = ⊤ :=
      (domainBarrier_eq_top_iff_seam_disjoint B (D := B.model.Dsol)
        (fun _ hx => hx)).mp hdisj
    have hgap := CISEAM.exists_pos_gap_of_seam_disjoint a b d ha hb hd
      hcompact hdisj
    exact ⟨hgap, htop, domainRate_eq_zero_of_barrier_top htop⟩
  · intro hne
    have hzero := domainBarrier_eq_zero_of_seam_nonempty B
      (D := B.model.Dsol) hne
    have hacc := CISEAM.exists_zero_gap_of_inter_nonempty a b d hne
    exact ⟨hzero, hacc⟩
  · exact RIMCONF.rate_agg_le_sol B.model hA hkB hT
  · intro hdisj γ
    exact path_obstruction_transfer hdisj γ
  · intro hne
    exact barrier_mono_seam B hne

namespace Witness

/-- Canonical bridge for the positive-gap witness of TH-000235:
`a = 1`, `b = 1`, `d = 0`, `D = [0,1]`, with `Dsol = Dagg = D`.

  TH-000235 正能隙见证的典范桥：`a = 1`、`b = 1`、`d = 0`、
  `D = [0,1]`，并取 `Dsol = Dagg = D`。 -/
def positiveGapBridge :
    SeamBridge CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD :=
  canonicalSeamBridge CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD
    CISEAM.witnessDomain CISEAM.witnessDomain (fun _ hx => hx)
    RIMCONF.MotionCoordinate.torsional

/-- **Non-empty concrete witness (positive-gap branch).**  For the explicit
two-level data `a = 1`, `b = 1`, `d = 0` on the compact domain `[0,1]`:

* the seam is empty (`CISEAM.witness_seam_eq_empty`);
* the gap has the explicit uniform lower bound `ε = 1`
  (`CISEAM.witness_explicit_epsilon`, since `ΔE = √5`);
* the RIMCONF barrier equals `+∞`;
* the RIMCONF rate for `A = kB = T = 1` equals `0`.

  Thus the positive-gap branch of `ChemRelation.Result` is realized by a
  concrete model and the composition is not vacuous.

  **非空具体见证（正能隙分支）。** 对显式二态数据 `a = 1`、`b = 1`、
  `d = 0` 与紧致域 `[0,1]`：缝为空；能隙有显式一致下界 `ε = 1`（因
  `ΔE = √5`）；RIMCONF 势垒为 `+∞`；当 `A = kB = T = 1` 时 RIMCONF 速率为
  `0`。故主结果的正能隙分支由具体模型实现，组合并非空泛。 -/
theorem witness_Result :
    (CISEAM.witnessDomain ∩
        CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD = ∅) ∧
    (∃ ε > 0, ∀ q ∈ CISEAM.witnessDomain,
      ε ≤ CISEAM.gap CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD q) ∧
    RIMCONF.domainBarrier positiveGapBridge.model CISEAM.witnessDomain = ⊤ ∧
    RIMCONF.domainRate positiveGapBridge.model 1 1 1 CISEAM.witnessDomain = 0 := by
  have hdisj : CISEAM.witnessDomain ∩
      CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD = ∅ := by
    rw [CISEAM.witness_seam_eq_empty]
    exact Set.inter_empty _
  have hres := Result (Q := ℝ) (a := CISEAM.witnessA) (b := CISEAM.witnessB)
    (d := CISEAM.witnessD) continuous_const continuous_const continuous_const
    positiveGapBridge CISEAM.witnessDomain_isCompact
    (A := 1) (kB := 1) (T := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hdisj, CISEAM.witness_explicit_epsilon,
    (hres.2.1 hdisj).2.1, (hres.2.1 hdisj).2.2⟩

/-- Canonical bridge for the crossing witness of TH-000235:
`a(q) = q`, `b(q) = q`, `d = 0`, `D = {0}`, with `Dsol = Dagg = D`.

  TH-000235 交叉见证的典范桥：`a(q) = q`、`b(q) = q`、`d = 0`、
  `D = {0}`，并取 `Dsol = Dagg = D`。 -/
def crossingBridge :
    SeamBridge CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD :=
  canonicalSeamBridge CISEAM.witnessCrossA CISEAM.witnessCrossB
    CISEAM.witnessCrossD CISEAM.witnessCrossDomain CISEAM.witnessCrossDomain
    (fun _ hx => hx) RIMCONF.MotionCoordinate.torsional

/-- **Non-empty concrete witness (accessible-seam branch).**  For
`a(q) = q`, `b(q) = q`, `d = 0` on `D = {0}`, the seam is `{0}` and meets `D`;
the RIMCONF barrier is `0` and, for `A = kB = T = 1`, the RIMCONF rate is `1`.

  **非空具体见证（缝可达分支）。** 对 `a(q) = q`、`b(q) = q`、`d = 0`
  与 `D = {0}`：缝为 `{0}` 且与 `D` 相交；RIMCONF 势垒为 `0`，当
  `A = kB = T = 1` 时速率为 `1`。 -/
theorem witness_Result_crossing :
    (CISEAM.witnessCrossDomain ∩
        CISEAM.seam CISEAM.witnessCrossA CISEAM.witnessCrossB
          CISEAM.witnessCrossD).Nonempty ∧
    RIMCONF.domainBarrier crossingBridge.model CISEAM.witnessCrossDomain =
      ((0 : ℝ) : WithTop ℝ) ∧
    RIMCONF.domainRate crossingBridge.model 1 1 1 CISEAM.witnessCrossDomain = 1 := by
  have hne := CISEAM.witnessCross_inter_nonempty
  have hbar := domainBarrier_eq_zero_of_seam_nonempty crossingBridge
    (D := CISEAM.witnessCrossDomain) hne
  have hrate : RIMCONF.domainRate crossingBridge.model 1 1 1
      CISEAM.witnessCrossDomain = 1 := by
    unfold RIMCONF.domainRate
    rw [hbar, RIMCONF.rateConstant_coe]
    simp
  exact ⟨hne, hbar, hrate⟩

end Witness

end

end ChemRelation
