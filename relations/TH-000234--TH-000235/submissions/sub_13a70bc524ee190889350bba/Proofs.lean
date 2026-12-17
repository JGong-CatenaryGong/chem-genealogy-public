/-
  Proofs for the conditional composition between TH-000234 (RIMCONF) and
  TH-000235 (CISEAM) under the explicit bridge of `Definitions.lean`.

  The bridge identifies the left-hand funnel with the CI seam, the left-hand
  free energy with the adiabatic gap, and the left-hand reactant reference with
  zero.  Under this bridge we prove:

  * the RIMCONF extended barrier is `+∞` exactly when the confined domain
    avoids the CI seam (`domainBarrier_eq_top_iff_seam_disjoint`);
  * when the domain meets the seam, the RIMCONF barrier is `0`
    (`domainBarrier_eq_zero_of_seam_nonempty`), using the left model's
    nonnegativity of the gap;
  * the RIMCONF path obstruction transfers to `CISEAM.ConfinedPath` paths on
    `[0,1]` by extending a path to all of `ℝ` with a clamps
    (`path_obstruction_transfer`), so the right-hand path-exclusion conclusion
    is recovered from the left-hand theorem;
  * the RIMCONF rate inequality and barrier monotonicity apply to the
    seam-defined model (`rate_agg_le_sol`, `barrier_agg_ge_sol`).

  桥接证明：在显式桥下，左侧扩展势垒恰在约束域避开 CI 缝时为 `+∞`；
  域与缝相交时势垒为 `0`；左侧路径阻断定理经实数轴夹紧延拓传递到右侧
  `[0,1]` 路径；左侧速率不等式与势垒单调性适用于缝模型。
-/
import Definitions
import Mathlib.Topology.Order.OrderClosed

noncomputable section

namespace ChemRelation

open Classical

variable {Q : Type*} [TopologicalSpace Q]

/-- **Extended barrier versus seam avoidance.**  For any model satisfying the
bridge fields `funnel_eq`, `energy_eq`, `reference_eq`, and any accessible
subdomain `D ⊆ Dsol`, the RIMCONF barrier is `+∞` exactly when `D` is disjoint
from the CI seam.  The proof only needs the funnel identification and the
general left-hand barrier facts.

  扩展势垒与缝规避的等价：在桥接字段下，对任意可达子域 `D ⊆ Dsol`，
  RIMCONF 势垒为 `+∞` 当且仅当 `D` 与 CI 缝不交。 -/
lemma domainBarrier_eq_top_iff_seam_disjoint {a b d : Q → ℝ}
    (B : SeamBridge a b d) {D : Set Q} (hD : D ⊆ B.model.Dsol) :
    D ∩ CISEAM.seam a b d = ∅ ↔ RIMCONF.domainBarrier B.model D = ⊤ := by
  constructor
  · intro hdisj
    have hC : D ∩ B.model.C = ∅ := by
      rw [B.funnel_eq]
      exact hdisj
    unfold RIMCONF.domainBarrier
    exact RIMCONF.barrier_eq_top_of_empty B.model.F B.model.FR hC
  · intro htop
    by_contra hne
    have hne' : (D ∩ B.model.C).Nonempty := by
      rw [B.funnel_eq]
      exact Set.nonempty_iff_ne_empty.mpr hne
    exact (RIMCONF.barrier_finite_of_nonempty B.model hD hne') htop

/-- **Zero barrier when the seam is accessible.**  If the domain meets the CI
seam, then the bridge model's free energy vanishes at a seam point, while it is
nonnegative everywhere; hence the RIMCONF infimum equals `0`.

  缝可达时势垒为零：若域与 CI 缝相交，则在缝点自由能为零而在别处非负，
  故 RIMCONF 下确界为 `0`。 -/
lemma domainBarrier_eq_zero_of_seam_nonempty {a b d : Q → ℝ}
    (B : SeamBridge a b d) {D : Set Q}
    (hne : (D ∩ CISEAM.seam a b d).Nonempty) :
    RIMCONF.domainBarrier B.model D = ((0 : ℝ) : WithTop ℝ) := by
  unfold RIMCONF.domainBarrier RIMCONF.barrier
  rw [B.funnel_eq, B.energy_eq, B.reference_eq]
  simp
  obtain ⟨q0, hq0⟩ := hne
  have hzero : CISEAM.gap a b d q0 = 0 := by
    have hmem : q0 ∈ CISEAM.seam a b d := hq0.2
    rw [CISEAM.seam_eq_zeroSet] at hmem
    exact hmem
  let S : Set (WithTop ℝ) :=
    (fun q => (CISEAM.gap a b d q : WithTop ℝ)) '' (D ∩ CISEAM.seam a b d)
  change sInf S = ((0 : ℝ) : WithTop ℝ)
  have hSne : S.Nonempty :=
    ⟨((CISEAM.gap a b d q0 : ℝ) : WithTop ℝ), q0, hq0, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨((0 : ℝ) : WithTop ℝ), ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact WithTop.coe_le_coe.mpr (Real.sqrt_nonneg _)
  have hle : sInf S ≤ ((0 : ℝ) : WithTop ℝ) := by
    refine csInf_le hSbdd ?_
    refine ⟨q0, hq0, ?_⟩
    simp [hzero]
  have hge : ((0 : ℝ) : WithTop ℝ) ≤ sInf S :=
    le_csInf hSne (by
      rintro _ ⟨q, _, rfl⟩
      exact WithTop.coe_le_coe.mpr (Real.sqrt_nonneg _))
  exact le_antisymm hle hge

/-- At an infinite barrier the RIMCONF rate constant vanishes.

  势垒为 `+∞` 时 RIMCONF 速率常数为零。 -/
lemma domainRate_eq_zero_of_barrier_top {M : RIMCONF.ConfinementModel Q}
    {A kB T : ℝ} {D : Set Q}
    (htop : RIMCONF.domainBarrier M D = ⊤) :
    RIMCONF.domainRate M A kB T D = 0 := by
  unfold RIMCONF.domainRate
  rw [htop]
  exact RIMCONF.rateConstant_top A kB T

/-- At a zero barrier the RIMCONF rate constant equals the prefactor `A`.

  势垒为零时 RIMCONF 速率常数等于前因子 `A`。 -/
lemma domainRate_eq_A_of_barrier_zero {M : RIMCONF.ConfinementModel Q}
    {A kB T : ℝ} {D : Set Q}
    (hzero : RIMCONF.domainBarrier M D = ((0 : ℝ) : WithTop ℝ)) :
    RIMCONF.domainRate M A kB T D = A := by
  unfold RIMCONF.domainRate
  rw [hzero, RIMCONF.rateConstant_coe]
  simp

/-- **Path-obstruction transfer.**  If the confined domain avoids the CI seam,
then the RIMCONF path-obstruction theorem (for paths `ℝ → Q` whose whole image
lies in the aggregate domain) implies the CISEAM conclusion for
`CISEAM.ConfinedPath` paths on `[0, 1]`: no point of the path lies in the
seam.  A path on `[0, 1]` is extended to a continuous path on all of `ℝ` by
clamping the parameter to `[0, 1]`.

  路径阻断传递：若约束域避开 CI 缝，则左侧针对 `ℝ → Q` 全像路径的阻断
  定理，经参数夹紧延拓，推出右侧 `[0,1]` 上 `CISEAM.ConfinedPath` 的结论：
  路径不经过缝。 -/
lemma path_obstruction_transfer {a b d : Q → ℝ} {D : Set Q}
    (hdisj : D ∩ CISEAM.seam a b d = ∅) (γ : CISEAM.ConfinedPath D) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ CISEAM.seam a b d := by
  let M : RIMCONF.ConfinementModel Q :=
    seamModel a b d D D (fun _ hx => hx) RIMCONF.MotionCoordinate.torsional
  have hMdisj : M.Dagg ∩ M.C = ∅ := by
    simpa [M, seamModel] using hdisj
  have hnot : ¬ ∃ δ : ℝ → Q,
      Continuous δ ∧ (∀ t, δ t ∈ M.Dagg) ∧ ∃ t, δ t ∈ M.C :=
    RIMCONF.no_path_from_agg_reaches_C M hMdisj
  let clamp : ℝ → ℝ := fun t => min (max t 0) 1
  have hclamp_cont : Continuous clamp :=
    (continuous_id.max continuous_const).min continuous_const
  let δ : ℝ → Q := fun t => γ.toFun (clamp t)
  have hδ_cont : Continuous δ := γ.continuous_toFun.comp hclamp_cont
  have hδ_mem : ∀ t, δ t ∈ M.Dagg := by
    intro t
    have hmem : clamp t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · exact le_min (le_max_right t 0) zero_le_one
      · exact min_le_right _ _
    simpa [M, seamModel, δ] using γ.mem_Icc (clamp t) hmem
  intro t0 ht0 htC
  have hclamp_t0 : clamp t0 = t0 := by
    have h0 : (0 : ℝ) ≤ t0 := ht0.1
    have h1 : t0 ≤ 1 := ht0.2
    show min (max t0 0) 1 = t0
    rw [max_eq_left h0, min_eq_left h1]
  have hδ_hit : δ t0 ∈ M.C := by
    have hδ : δ t0 = γ.toFun t0 := by simp [δ, hclamp_t0]
    rw [hδ]
    simpa [M, seamModel] using htC
  exact hnot ⟨δ, hδ_cont, hδ_mem, t0, hδ_hit⟩

/-- **Barrier monotonicity under the bridge.**  The left-hand barrier
monotonicity `B(Dagg) ≥ B(Dsol)` for a nonempty aggregate seam intersection
transfers to the bridge model.

  桥下势垒单调性：左侧 `B(Dagg) ≥ B(Dsol)`（聚集体缝交集非空时）传递到
  桥模型。 -/
lemma barrier_mono_seam {a b d : Q → ℝ} (B : SeamBridge a b d)
    (hne : (B.model.Dagg ∩ CISEAM.seam a b d).Nonempty) :
    RIMCONF.domainBarrier B.model B.model.Dsol ≤
      RIMCONF.domainBarrier B.model B.model.Dagg := by
  have hne' : (B.model.Dagg ∩ B.model.C).Nonempty := by
    rw [B.funnel_eq]
    exact hne
  exact RIMCONF.barrier_agg_ge_sol B.model hne'

end ChemRelation
