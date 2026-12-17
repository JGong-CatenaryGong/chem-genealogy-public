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
import Proofs.Barrier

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
