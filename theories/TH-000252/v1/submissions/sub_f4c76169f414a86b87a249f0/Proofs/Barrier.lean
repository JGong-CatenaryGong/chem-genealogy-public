/-
  ChemLean.AIES — Barrier and sublevel-order lemmas.

  【中文】本模块证明有效势排序、可达域包含与势垒下确界单调性。
  [English] This module proves the pointwise effective-potential order, the
  accessible-domain inclusion, and monotonicity of the barrier infimum.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions

noncomputable section

namespace ChemLean.AIES

/-- 【中文】某个实像集在 $\mathbb R$ 中有下界，则同一像集作为
`WithTop ℝ` 中的像集也有下界，且可取同一个有限下界。
[English] If a real image set is bounded below in $\mathbb R$, then the same
image set, viewed in `WithTop ℝ`, is bounded below with the same finite lower
bound. -/
lemma bddBelow_withTop_of_bddBelow {Q : Type*} {F : Potential Q} {F_R : ℝ}
    {D C : Set Q}
    (h : BddBelow ((fun q => F q - F_R) '' (D ∩ C))) :
    BddBelow ((fun q => (F q - F_R : WithTop ℝ)) '' (D ∩ C)) := by
  rcases h with ⟨a, ha⟩
  refine ⟨(a : WithTop ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact WithTop.coe_le_coe.mpr (ha ⟨x, hx, rfl⟩)

/-- 【中文】当 $D\cap C=\varnothing$ 时，扩展势垒取 $+\infty$。
[English] When $D\cap C=\varnothing$, the extended barrier equals $+\infty$. -/
lemma barrier_of_empty {Q : Type*} (F : Potential Q) (F_R : ℝ)
    (D C : Set Q) (h : D ∩ C = ∅) :
    barrier F F_R D C = ⊤ := by
  simp [barrier, h]

/-- 【中文】若 $D\cap C$ 非空且 $F-F_R$ 在其上有下界，则势垒不是
$+\infty$，即对应有限值。
[English] If $D\cap C$ is nonempty and $F-F_R$ is bounded below on it, then the
barrier is not $+\infty$, i.e. it corresponds to a finite value. -/
lemma barrier_ne_top_of_finite {Q : Type*} (F : Potential Q) (F_R : ℝ)
    (D C : Set Q) (h : BarrierFinite F F_R D C) :
    barrier F F_R D C ≠ ⊤ := by
  obtain ⟨hNE, hBdd⟩ := h
  obtain ⟨q, hq⟩ := hNE
  have hBddTop : BddBelow
      ((fun q => (F q - F_R : WithTop ℝ)) '' (D ∩ C)) :=
    bddBelow_withTop_of_bddBelow hBdd
  have hmem : ((F q - F_R : ℝ) : WithTop ℝ) ∈
      ((fun q => (F q - F_R : WithTop ℝ)) '' (D ∩ C)) :=
    ⟨q, hq, rfl⟩
  have hle : barrier F F_R D C ≤ ((F q - F_R : ℝ) : WithTop ℝ) := by
    unfold barrier
    exact csInf_le hBddTop hmem
  intro htop
  rw [htop] at hle
  exact (not_le_of_gt (WithTop.coe_lt_top (F q - F_R)) hle)

/-- 【中文】若 $U_{sol}\le U_{agg}$ 逐点成立，则
$F_{sol}=F_0+U_{sol}\le F_0+U_{agg}=F_{agg}$ 逐点成立。
[English] If $U_{sol}\le U_{agg}$ pointwise, then
$F_{sol}=F_0+U_{sol}\le F_0+U_{agg}=F_{agg}$ pointwise. -/
lemma effectivePotential_sol_le_agg_core {Q : Type*}
    (F0 U_sol U_agg : Potential Q) (hU : ∀ q, U_sol q ≤ U_agg q) :
    ∀ q, effectivePotential F0 U_sol q ≤ effectivePotential F0 U_agg q := by
  intro q
  exact add_le_add (le_refl (F0 q)) (hU q)

/-- 【中文】固定截断 $E$ 下，$F_{sol}\le F_{agg}$ 逐点成立推出
$D_{agg}(E)\subseteq D_{sol}(E)$。
[English] At a fixed cutoff $E$, pointwise $F_{sol}\le F_{agg}$ implies
$D_{agg}(E)\subseteq D_{sol}(E)$. -/
lemma accessible_agg_subset_sol_core {Q : Type*}
    (F0 U_sol U_agg : Potential Q) (hU : ∀ q, U_sol q ≤ U_agg q) (E : ℝ) :
    accessibleDomain F0 U_agg E ⊆ accessibleDomain F0 U_sol E := by
  intro q hq
  exact le_trans (effectivePotential_sol_le_agg_core F0 U_sol U_agg hU q) hq

/-- 【中文】核心下确界论证：在 $D_{agg}(E)\cap C$ 非空、相关像集有下界时，
$B_{sol}(E)\le B_{agg}(E)$。证明把 $B_{sol}(E)$ 写成 $D_{sol}(E)\cap C$ 上
像集的下确界，再逐点使用 $F_{sol}\le F_{agg}$，最后用下确界的最小性。
[English] Core infimum argument: if $D_{agg}(E)\cap C$ is nonempty and the
relevant image sets are bounded below, then $B_{sol}(E)\le B_{agg}(E)$. The
proof writes $B_{sol}(E)$ as the infimum on $D_{sol}(E)\cap C$, uses
$F_{sol}\le F_{agg}$ pointwise, and concludes by minimality of the infimum. -/
lemma barrier_sol_le_agg_core {Q : Type*}
    (F0 U_sol U_agg : Potential Q) (C : Set Q) (E F_R : ℝ)
    (hU : ∀ q, U_sol q ≤ U_agg q)
    (hSolFinite : BarrierFinite (effectivePotential F0 U_sol) F_R
      (accessibleDomain F0 U_sol E) C)
    (hAggFinite : BarrierFinite (effectivePotential F0 U_agg) F_R
      (accessibleDomain F0 U_agg E) C) :
    barrier (effectivePotential F0 U_sol) F_R
        (accessibleDomain F0 U_sol E) C ≤
      barrier (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C := by
  unfold barrier
  have hSolBdd := hSolFinite.bddBelow
  have hAggBdd := hAggFinite.bddBelow
  have hSolNE := hSolFinite.nonempty
  have hAggNE := hAggFinite.nonempty
  let Ssol : Set (WithTop ℝ) :=
    (fun q => (effectivePotential F0 U_sol q - F_R : WithTop ℝ)) ''
      (accessibleDomain F0 U_sol E ∩ C)
  let Sagg : Set (WithTop ℝ) :=
    (fun q => (effectivePotential F0 U_agg q - F_R : WithTop ℝ)) ''
      (accessibleDomain F0 U_agg E ∩ C)
  have hSolBddTop : BddBelow Ssol :=
    bddBelow_withTop_of_bddBelow hSolBdd
  have hAggBddTop : BddBelow Sagg :=
    bddBelow_withTop_of_bddBelow hAggBdd
  have hAggNEtop : Sagg.Nonempty := hAggNE.image _
  have hSolNEtop : Ssol.Nonempty := hSolNE.image _
  rw [le_csInf_iff hAggBddTop hAggNEtop]
  rintro y ⟨q, hq, rfl⟩
  have hqSol : q ∈ accessibleDomain F0 U_sol E ∩ C :=
    ⟨accessible_agg_subset_sol_core F0 U_sol U_agg hU E hq.1, hq.2⟩
  have hSolLe : sInf Ssol ≤
      ((effectivePotential F0 U_sol q - F_R : ℝ) : WithTop ℝ) := by
    exact csInf_le hSolBddTop ⟨q, hqSol, rfl⟩
  have hpoint : ((effectivePotential F0 U_sol q - F_R : ℝ) : WithTop ℝ) ≤
      ((effectivePotential F0 U_agg q - F_R : ℝ) : WithTop ℝ) := by
    exact WithTop.coe_le_coe.mpr (sub_le_sub_right
      (effectivePotential_sol_le_agg_core F0 U_sol U_agg hU q) F_R)
  exact le_trans hSolLe hpoint

end ChemLean.AIES
