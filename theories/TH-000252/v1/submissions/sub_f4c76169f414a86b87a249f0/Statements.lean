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
import Proofs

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
