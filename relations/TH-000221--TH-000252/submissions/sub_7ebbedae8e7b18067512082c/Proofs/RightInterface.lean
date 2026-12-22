/-
  Interface copy of accepted right formalization.
  theory_no: TH-000252
  version: 1
  submission_id: sub_f4c76169f414a86b87a249f0
  repo_path: theories/TH-000252/v1/submissions/sub_f4c76169f414a86b87a249f0
  repo_commit: 39e7d9172bd157dfb15b57123f757af736b94484

  Declaration names, signatures and proof terms are kept verbatim from the
  accepted `Definitions.lean`, `Proofs/Barrier.lean`, `Proofs/Checks.lean` and
  `Statements.lean`. Module-local imports (`Definitions`, `Proofs.Barrier`,
  `Proofs.Checks`, `Proofs`) are hoisted/removed so that the file is
  self-contained as `Proofs.RightInterface`, and `noncomputable section`
  scopes left open by the original module boundaries are closed with `end`
  at the original file boundaries.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.WithTop

/- ===== Verbatim source body from `right_Definitions.lean` (module-local imports removed) ===== -/
/-
  ChemLean.AIES — Aggregation Structure to Accessible-Configuration Confinement
  Theory card TH-000252, version 1.

  【中文】本模块定义理论卡的工作模型对象：核构型空间上的自由能函数、环境依赖
  约束势、有效势 $F_s=F_0+U_s$、可达子能级域
  $D_s(E)=\{q\mid F_s(q)\le E\}$，以及带 $+\infty$ 约定的扩展势垒
  $B_s(E)=\inf_{q\in D_s(E)\cap C}(F_s(q)-F_R)$。

  [English] This module defines the working-model objects of the theory card:
  free-energy functions, environment-dependent confinement potentials, the
  effective potential $F_s=F_0+U_s$, accessible sublevel domains
  $D_s(E)=\{q\mid F_s(q)\le E\}$, and the extended barrier
  $B_s(E)=\inf_{q\in D_s(E)\cap C}(F_s(q)-F_R)$ with its $+\infty$
  convention.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/

noncomputable section

namespace ChemLean.AIES

/-- 【中文】核构型空间 $Q$ 上的实值能量函数。所有能量取同一能量单位。
[English] A real-valued energy function on the nuclear-configuration space $Q$.
All energies use one common energy unit. -/
def Potential (Q : Type*) := Q → ℝ

/-- 【中文】有效自由能 $F_s(q)=F_0(q)+U_s(q)$。
[English] The effective free energy $F_s(q)=F_0(q)+U_s(q)$. -/
def effectivePotential {Q : Type*} (F0 U : Potential Q) : Potential Q :=
  fun q => F0 q + U q

/-- 【中文】固定能量截断 $E$ 下的子能级集 $\{q\mid F(q)\le E\}$。
[English] The sublevel set $\{q\mid F(q)\le E\}$ at a fixed energy cutoff $E$. -/
def sublevel {Q : Type*} (F : Potential Q) (E : ℝ) : Set Q :=
  {q | F q ≤ E}

/-- 【中文】可达子能级域 $D_s(E)=\{q\mid F_s(q)\le E\}$。
[English] The accessible sublevel domain $D_s(E)=\{q\mid F_s(q)\le E\}$. -/
def accessibleDomain {Q : Type*} (F0 U : Potential Q) (E : ℝ) : Set Q :=
  sublevel (effectivePotential F0 U) E

/-- 【中文】扩展活化势垒
$$B(D)=\inf_{q\in D\cap C}(F(q)-F_R).$$
在 `WithTop ℝ` 中取像集的下确界：当 $D\cap C=\varnothing$ 时
`sInf ∅ = ⊤`，正好给出 $B(D)=+\infty$ 的约定。非空但无下界的情形不在主定理的
有限势垒条件下；主定理以 `BarrierFinite` 显式要求相关下确界有限。
[English] The extended activation barrier
$$B(D)=\inf_{q\in D\cap C}(F(q)-F_R).$$
The infimum is taken in `WithTop ℝ`; when $D\cap C=\varnothing$,
`sInf ∅ = ⊤` implements the convention $B(D)=+\infty$. The nonempty
unbounded-below case lies outside the finite-barrier hypothesis of the primary
theorem, which uses `BarrierFinite` to require the relevant infima to be finite
explicitly. -/
noncomputable def barrier {Q : Type*} (F : Potential Q) (F_R : ℝ)
    (D C : Set Q) : WithTop ℝ :=
  sInf ((fun q => (F q - F_R : WithTop ℝ)) '' (D ∩ C))

/-- 【中文】“相关非空下确界有限”的显式谓词：$D\cap C$ 非空，且
$F-F_R$ 在 $D\cap C$ 上的像集在 $\mathbb R$ 中有下界。
[English] The explicit predicate that the relevant nonempty infimum is finite:
$D\cap C$ is nonempty and the image of $F-F_R$ on $D\cap C$ is bounded below in
$\mathbb R$. -/
def BarrierFinite {Q : Type*} (F : Potential Q) (F_R : ℝ)
    (D C : Set Q) : Prop :=
  (D ∩ C).Nonempty ∧ BddBelow ((fun q => F q - F_R) '' (D ∩ C))

namespace BarrierFinite

/-- 【中文】非空性分量的解包引理。
[English] Unpacking lemma for the nonemptiness component. -/
lemma nonempty {Q : Type*} {F : Potential Q} {F_R : ℝ} {D C : Set Q}
    (h : BarrierFinite F F_R D C) : (D ∩ C).Nonempty :=
  h.1

/-- 【中文】下界性分量的解包引理。
[English] Unpacking lemma for the bounded-below component. -/
lemma bddBelow {Q : Type*} {F : Potential Q} {F_R : ℝ} {D C : Set Q}
    (h : BarrierFinite F F_R D C) :
    BddBelow ((fun q => F q - F_R) '' (D ∩ C)) :=
  h.2

end BarrierFinite

/-- 【中文】单位与参考态约定，复用 kernel 的
`ChemLean.Kernel.QuantityConvention`。$F_0,U_{sol},U_{agg},F_s,E,F_R$ 与
势垒取共同能量单位；不使用额外的热力学标准态。
[English] Unit and reference-state convention, reusing the kernel
`ChemLean.Kernel.QuantityConvention`. The quantities
$F_0,U_{sol},U_{agg},F_s,E,F_R$ and the barrier use one common energy unit;
no additional thermodynamic standard state is introduced. -/
def aiesConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "F_0, U_sol, U_agg, F_s, E, F_R, D_s(E), B_s(E)"
  unit := "common energy unit for F_0, U_sol, U_agg, F_s, E, F_R and B_s(E); all values are real"
  reference := "common reactant reference F_R for the selected funnel C; no additional thermodynamic standard state"

end ChemLean.AIES
end

/- ===== Verbatim source body from `right_Proofs_Barrier.lean` (module-local imports removed) ===== -/
/-
  ChemLean.AIES — Barrier and sublevel-order lemmas.

  【中文】本模块证明有效势排序、可达域包含与势垒下确界单调性。
  [English] This module proves the pointwise effective-potential order, the
  accessible-domain inclusion, and monotonicity of the barrier infimum.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/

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
end

/- ===== Verbatim source body from `right_Proofs_Checks.lean` (module-local imports removed) ===== -/
/-
  ChemLean.AIES — Concrete nontriviality checks.

  【中文】本模块在实轴 $Q=\mathbb R$ 上给出具体模型：
  $F_0=0$、$U_{sol}=0$、$U_{agg}(q)=q^2$、$E=1$、$C=\mathbb R$、
  $F_R=0$。此时 $D_{sol}(1)=\mathbb R$、$D_{agg}(1)=[-1,1]$，域包含严格，
  但两端势垒都等于 $0$。这验证假设可同时满足，并说明严格的域包含本身并不
  迫使势垒严格升高。

  [English] This module supplies a concrete model on $Q=\mathbb R$:
  $F_0=0$, $U_{sol}=0$, $U_{agg}(q)=q^2$, $E=1$, $C=\mathbb R$,
  and $F_R=0$. Then $D_{sol}(1)=\mathbb R$ and
  $D_{agg}(1)=[-1,1]$; the domain inclusion is strict, while both barriers
  equal $0$. This verifies that the hypotheses are jointly satisfiable and shows
  that strict domain inclusion alone does not force a strict barrier increase.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/

noncomputable section

namespace ChemLean.AIES

/-- 【中文】检验模型中的参考自由能函数 $F_0(q)=0$。
[English] The reference free-energy function $F_0(q)=0$ in the test model. -/
def witnessF0 : ℝ → ℝ := fun _ => 0

/-- 【中文】检验模型中的溶液环境势 $U_{sol}(q)=0$。
[English] The solution-environment potential $U_{sol}(q)=0$ in the test model. -/
def witnessUsol : ℝ → ℝ := fun _ => 0

/-- 【中文】检验模型中的聚集环境势 $U_{agg}(q)=q^2$。
[English] The aggregate-environment potential $U_{agg}(q)=q^2$ in the test model. -/
def witnessUagg : ℝ → ℝ := fun q => q ^ 2

/-- 【中文】检验模型中的能量截断 $E=1$。
[English] The energy cutoff $E=1$ in the test model. -/
def witnessE : ℝ := 1

/-- 【中文】检验模型中的共同反应物参考 $F_R=0$。
[English] The common reactant reference $F_R=0$ in the test model. -/
def witnessFR : ℝ := 0

/-- 【中文】检验模型中的漏斗 $C=\mathbb R$。
[English] The funnel $C=\mathbb R$ in the test model. -/
def witnessC : Set ℝ := Set.univ

/-- 【中文】在检验模型中，$F_{sol}$ 与 $F_{agg}$ 在 $q=2$ 处严格有序。
[English] In the test model, $F_{sol}$ and $F_{agg}$ are strictly ordered at
$q=2$. -/
lemma witness_pointwise_strict_core :
    effectivePotential witnessF0 witnessUsol 2 <
      effectivePotential witnessF0 witnessUagg 2 := by
  norm_num [effectivePotential, witnessF0, witnessUsol, witnessUagg]

/-- 【中文】在检验模型中，$D_{agg}(1)\subsetneq D_{sol}(1)$：
$2\in D_{sol}(1)$ 但 $2\notin D_{agg}(1)$。
[English] In the test model, $D_{agg}(1)\subsetneq D_{sol}(1)$:
$2\in D_{sol}(1)$ but $2\notin D_{agg}(1)$. -/
lemma witness_domain_strict_core :
    2 ∈ accessibleDomain witnessF0 witnessUsol witnessE ∧
      2 ∉ accessibleDomain witnessF0 witnessUagg witnessE := by
  constructor <;>
    norm_num [accessibleDomain, sublevel, effectivePotential, witnessF0, witnessUsol,
      witnessUagg, witnessE]

/-- 【中文】检验模型中 $B_{sol}(1)$ 对应的 `BarrierFinite` 条件成立。
[English] The `BarrierFinite` condition for $B_{sol}(1)$ holds in the test
model. -/
lemma witness_sol_finite :
    BarrierFinite (effectivePotential witnessF0 witnessUsol) witnessFR
      (accessibleDomain witnessF0 witnessUsol witnessE) witnessC := by
  constructor
  · refine ⟨0, ?_⟩
    norm_num [accessibleDomain, sublevel, effectivePotential, witnessF0, witnessUsol,
      witnessE, witnessC]
  · refine ⟨0, ?_⟩
    rintro y ⟨q, _hq, rfl⟩
    norm_num [effectivePotential, witnessF0, witnessUsol, witnessFR]

/-- 【中文】检验模型中 $B_{agg}(1)$ 对应的 `BarrierFinite` 条件成立。
[English] The `BarrierFinite` condition for $B_{agg}(1)$ holds in the test
model. -/
lemma witness_agg_finite :
    BarrierFinite (effectivePotential witnessF0 witnessUagg) witnessFR
      (accessibleDomain witnessF0 witnessUagg witnessE) witnessC := by
  constructor
  · refine ⟨0, ?_⟩
    norm_num [accessibleDomain, sublevel, effectivePotential, witnessF0, witnessUagg,
      witnessE, witnessC]
  · refine ⟨0, ?_⟩
    rintro y ⟨q, _hq, rfl⟩
    simpa [effectivePotential, witnessF0, witnessUagg, witnessFR] using sq_nonneg q

/-- 【中文】检验模型中两个势垒都等于 $0$，尽管域包含是严格的。
[English] In the test model both barriers equal $0$, even though the domain
inclusion is strict. -/
lemma witness_barriers_equal_core :
    barrier (effectivePotential witnessF0 witnessUsol) witnessFR
        (accessibleDomain witnessF0 witnessUsol witnessE) witnessC = 0 ∧
      barrier (effectivePotential witnessF0 witnessUagg) witnessFR
        (accessibleDomain witnessF0 witnessUagg witnessE) witnessC = 0 := by
  constructor
  · apply le_antisymm
    · apply csInf_le
      · exact bddBelow_withTop_of_bddBelow witness_sol_finite.bddBelow
      · exact ⟨0, ⟨by
          norm_num [accessibleDomain, sublevel, effectivePotential, witnessF0,
            witnessUsol, witnessE, witnessC], by simp [witnessC]⟩, by
            norm_num [effectivePotential, witnessF0, witnessUsol, witnessFR]⟩
    · apply le_csInf
      · exact (witness_sol_finite.nonempty).image _
      · rintro y ⟨q, _hq, rfl⟩
        norm_num [effectivePotential, witnessF0, witnessUsol, witnessFR]
  · apply le_antisymm
    · apply csInf_le
      · exact bddBelow_withTop_of_bddBelow witness_agg_finite.bddBelow
      · exact ⟨0, ⟨by
          norm_num [accessibleDomain, sublevel, effectivePotential, witnessF0,
            witnessUagg, witnessE, witnessC], by simp [witnessC]⟩, by
            norm_num [effectivePotential, witnessF0, witnessUagg, witnessFR]⟩
    · apply le_csInf
      · exact (witness_agg_finite.nonempty).image _
      · rintro y ⟨q, _hq, rfl⟩
        simpa [effectivePotential, witnessF0, witnessUagg, witnessFR] using sq_nonneg q

/-- 【中文】主定理在检验模型中的直接实例，显示其假设可同时满足。
[English] A direct instance of the primary theorem in the test model, showing
that its hypotheses are jointly satisfiable. -/
lemma witness_main_instance_core :
    barrier (effectivePotential witnessF0 witnessUsol) witnessFR
        (accessibleDomain witnessF0 witnessUsol witnessE) witnessC ≤
      barrier (effectivePotential witnessF0 witnessUagg) witnessFR
        (accessibleDomain witnessF0 witnessUagg witnessE) witnessC :=
  barrier_sol_le_agg_core witnessF0 witnessUsol witnessUagg witnessC witnessE witnessFR
    (by
      intro q
      simpa [witnessUsol, witnessUagg] using sq_nonneg q)
    witness_sol_finite witness_agg_finite

end ChemLean.AIES
end

/- ===== Verbatim source body from `right_Statements.lean` (module-local imports removed) ===== -/
/-
  ChemLean.AIES — Public statement layer.

  【中文】本模块把理论卡 TH-000252 的陈述组装为公开定理：
  * `ChemLean.AIES.effectivePotential_sol_le_agg`：逐点有效势排序；
  * `ChemLean.AIES.accessible_agg_subset_sol`：可达子能级域包含；
  * `ChemLean.AIES.barrier_sol_le_agg`：势垒下确界单调性（主定理）；
  * 若干具体检验定理，说明假设可同时满足以及严格域包含不迫使严格势垒升高。

  [English] This module assembles the statements of theory card TH-000252 into
  public theorems:
  * `ChemLean.AIES.effectivePotential_sol_le_agg`: pointwise effective-potential
    order;
  * `ChemLean.AIES.accessible_agg_subset_sol`: accessible-sublevel-domain
    inclusion;
  * `ChemLean.AIES.barrier_sol_le_agg`: monotonicity of the barrier infimum (the
    primary theorem);
  * concrete check theorems showing that the hypotheses are jointly satisfiable
    and that strict domain inclusion does not force a strict barrier increase.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/

noncomputable section

namespace ChemLean.AIES

/-- 【中文】**逐点有效势排序**。若所有 $q\in Q$ 满足
$U_{sol}(q)\le U_{agg}(q)$，则所有 $q$ 满足
$F_{sol}(q)\le F_{agg}(q)$，其中 $F_s=F_0+U_s$。
[English] **Pointwise effective-potential order**. If
$U_{sol}(q)\le U_{agg}(q)$ for every $q\in Q$, then
$F_{sol}(q)\le F_{agg}(q)$ for every $q$, where $F_s=F_0+U_s$. -/
theorem effectivePotential_sol_le_agg
    {Q : Type*} (F0 U_sol U_agg : Potential Q)
    (hU : ∀ q, U_sol q ≤ U_agg q) :
    ∀ q, effectivePotential F0 U_sol q ≤ effectivePotential F0 U_agg q :=
  effectivePotential_sol_le_agg_core F0 U_sol U_agg hU

/-- 【中文】**可达域包含**。在固定截断 $E$ 下，若
$U_{sol}\le U_{agg}$ 逐点成立，则
$D_{agg}(E)\subseteq D_{sol}(E)$。
[English] **Accessible-domain inclusion**. At a fixed cutoff $E$, if
$U_{sol}\le U_{agg}$ pointwise, then
$D_{agg}(E)\subseteq D_{sol}(E)$. -/
theorem accessible_agg_subset_sol
    {Q : Type*} (F0 U_sol U_agg : Potential Q)
    (hU : ∀ q, U_sol q ≤ U_agg q) (E : ℝ) :
    accessibleDomain F0 U_agg E ⊆ accessibleDomain F0 U_sol E :=
  accessible_agg_subset_sol_core F0 U_sol U_agg hU E

/-- 【中文】**主定理：势垒下确界单调性**。令
$F_s=F_0+U_s$、$D_s(E)=\{q\mid F_s(q)\le E\}$，并假设
$U_{sol}\le U_{agg}$ 逐点成立。若
$D_{sol}(E)\cap C$ 与 $D_{agg}(E)\cap C$ 都非空且相应像集下有界（即
`BarrierFinite`），则以
$B_s(E)=\inf_{q\in D_s(E)\cap C}(F_s(q)-F_R)$ 定义的扩展势垒满足
$B_{sol}(E)\le B_{agg}(E)$。当交集为空时 $B_s(E)=+\infty$。
本定理不声称严格不等式 $B_{sol}(E)<B_{agg}(E)$。

[English] **Primary theorem: monotonicity of the barrier infimum**. Let
$F_s=F_0+U_s$ and $D_s(E)=\{q\mid F_s(q)\le E\}$, and assume
$U_{sol}\le U_{agg}$ pointwise. If both $D_{sol}(E)\cap C$ and
$D_{agg}(E)\cap C$ are nonempty and the relevant image sets are bounded below
(i.e. `BarrierFinite`), then the extended barriers
$B_s(E)=\inf_{q\in D_s(E)\cap C}(F_s(q)-F_R)$ satisfy
$B_{sol}(E)\le B_{agg}(E)$. When the intersection is empty, $B_s(E)=+\infty$.
The theorem does not assert the strict inequality
$B_{sol}(E)<B_{agg}(E)$. -/
theorem barrier_sol_le_agg
    {Q : Type*} (F0 U_sol U_agg : Potential Q) (C : Set Q) (E F_R : ℝ)
    (hU : ∀ q, U_sol q ≤ U_agg q)
    (hSolFinite : BarrierFinite (effectivePotential F0 U_sol) F_R
      (accessibleDomain F0 U_sol E) C)
    (hAggFinite : BarrierFinite (effectivePotential F0 U_agg) F_R
      (accessibleDomain F0 U_agg E) C) :
    barrier (effectivePotential F0 U_sol) F_R
        (accessibleDomain F0 U_sol E) C ≤
      barrier (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C :=
  barrier_sol_le_agg_core F0 U_sol U_agg C E F_R hU hSolFinite hAggFinite

/-- 【中文】检验定理：在实轴模型中，逐点有效势排序在 $q=2$ 处是严格的。
[English] Check theorem: in the real-line model, the pointwise
effective-potential order is strict at $q=2$. -/
theorem witness_pointwise_strict :
    effectivePotential witnessF0 witnessUsol 2 <
      effectivePotential witnessF0 witnessUagg 2 :=
  witness_pointwise_strict_core

/-- 【中文】检验定理：在实轴模型中，$D_{agg}(1)\subsetneq D_{sol}(1)$，
因为 $2\in D_{sol}(1)$ 而 $2\notin D_{agg}(1)$。
[English] Check theorem: in the real-line model,
$D_{agg}(1)\subsetneq D_{sol}(1)$, because $2\in D_{sol}(1)$ while
$2\notin D_{agg}(1)$. -/
theorem witness_domain_strict :
    2 ∈ accessibleDomain witnessF0 witnessUsol witnessE ∧
      2 ∉ accessibleDomain witnessF0 witnessUagg witnessE :=
  witness_domain_strict_core

/-- 【中文】检验定理：在实轴模型中，即使域包含严格，两个势垒仍都等于 $0$；
因此仅凭严格域包含不能推出严格势垒升高。
[English] Check theorem: in the real-line model, even though the domain
inclusion is strict, both barriers still equal $0$; hence strict domain
inclusion alone does not yield a strict barrier increase. -/
theorem witness_barriers_equal :
    barrier (effectivePotential witnessF0 witnessUsol) witnessFR
        (accessibleDomain witnessF0 witnessUsol witnessE) witnessC = 0 ∧
      barrier (effectivePotential witnessF0 witnessUagg) witnessFR
        (accessibleDomain witnessF0 witnessUagg witnessE) witnessC = 0 :=
  witness_barriers_equal_core

/-- 【中文】检验定理：主定理在实轴模型中的直接实例。
[English] Check theorem: a direct instance of the primary theorem in the
real-line model. -/
theorem witness_main_instance :
    barrier (effectivePotential witnessF0 witnessUsol) witnessFR
        (accessibleDomain witnessF0 witnessUsol witnessE) witnessC ≤
      barrier (effectivePotential witnessF0 witnessUagg) witnessFR
        (accessibleDomain witnessF0 witnessUagg witnessE) witnessC :=
  witness_main_instance_core

end ChemLean.AIES
end
