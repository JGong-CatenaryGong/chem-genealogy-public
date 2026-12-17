/-
  Proofs for the relation between TH-000252 (Aggregation Structure to
  Accessible-Configuration Confinement) and TH-000085 (Molecular-Mechanics
  Force Field).

  Under the explicit bridge premise `ChemRelation.bridgePremise U_sol U_agg`
  (`U_sol = 0`, `U_agg ≥ 0`) and the base-potential mapping
  `ChemRelation.mmPotential ff = MM.stericEnergy ff` on `Q = MM.Pos ι`, this
  file proves:

  * `mm_effectivePotential_order`: left pointwise potential order on the MM
    landscape (`F_sol ≤ F_agg`);
  * `mm_accessibleDomain_subset`: left accessible-domain inclusion
    (`D_agg(E) ⊆ D_sol(E)`) on `MM.Pos ι`;
  * `mm_barrier_mono`: left barrier monotonicity for any funnel `C`, cutoff
    `E`, reference `F_R` under the left finiteness hypotheses;
  * `mm_globalMin_domains`, `mm_globalMin_sol_finite`,
    `mm_globalMin_agg_finite`, `mm_globalMin_barrier_sol_eq`,
    `mm_globalMin_barrier_agg_eq` and `mm_globalMin_composition`: the right
    global-minimizer supplies membership in both domains, discharges both
    left finiteness hypotheses, and pins both barriers to `V(x) - F_R`;
  * `mm_globalMin_of_termwise`, `mm_equilibrium_of_termwise`: the right
    global-minimum and equilibrium theorems in the relation's vocabulary;
  * `result`: the bundled primary relation theorem.

  在显式桥前提 `bridgePremise U_sol U_agg`（`U_sol = 0`、`U_agg ≥ 0`）与
  基础势映射 `mmPotential ff = MM.stericEnergy ff`（定义域 `Q = MM.Pos ι`）下，
  本文件证明左工件的逐点势能排序、可达域包含与势垒单调性适用于 MM 能量景观；
  右工件全局极小定理给出同时属于两个可达域的构型 `x`，消去势垒定理的有限性
  假设并把两个势垒钉在 `V(x) - F_R`；右工件全局极小与平衡几何定理被收入
  统一词汇；最后打包为主关系定理 `result`。
-/
import Definitions

set_option linter.unusedVariables false

noncomputable section

open scoped Classical

namespace ChemRelation

/-! ## Generic screen for infimum equalities -/

/-- If `x ∈ D ∩ C` and `F(x) - F_R` is a lower bound for `F(q) - F_R` over
`q ∈ D ∩ C`, then the extended barrier `B(D) = inf_{q ∈ D ∩ C} (F(q) - F_R)`
equals `F(x) - F_R`.

若 `x ∈ D ∩ C` 且 `F(x) - F_R` 是 `F(q) - F_R` 在 `D ∩ C` 上的下界，则扩展
势垒 `B(D) = inf_{q ∈ D ∩ C} (F(q) - F_R)` 等于 `F(x) - F_R`。 -/
lemma barrier_eq_of_min {Q : Type*} {F : ChemLean.AIES.Potential Q}
    {F_R : ℝ} {D C : Set Q} {x : Q}
    (hx : x ∈ D ∩ C)
    (hlower : ∀ q ∈ D ∩ C, F x - F_R ≤ F q - F_R) :
    ChemLean.AIES.barrier F F_R D C = ((F x - F_R : ℝ) : WithTop ℝ) := by
  unfold ChemLean.AIES.barrier
  set S : Set (WithTop ℝ) :=
    (fun q => (F q - F_R : WithTop ℝ)) '' (D ∩ C)
  have hmem : ((F x - F_R : ℝ) : WithTop ℝ) ∈ S := ⟨x, hx, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨((F x - F_R : ℝ) : WithTop ℝ), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact WithTop.coe_le_coe.mpr (hlower q hq)
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro _ ⟨q, hq, rfl⟩
    exact WithTop.coe_le_coe.mpr (hlower q hq)

/-! ## Left monotonicity theorems on the MM energy landscape -/

/-- **Pointwise effective-potential order on the MM landscape.**  Under the
bridge premise the left solution potential is zero and the aggregate potential
is pointwise nonnegative, so `F_sol(q) = V(q) ≤ V(q) + U_agg(q) = F_agg(q)`.

**MM 能量景观上的逐点有效势排序。** 桥前提下溶液势为零、聚集势逐点非负，
故 `F_sol(q) = V(q) ≤ V(q) + U_agg(q) = F_agg(q)`。 -/
lemma mm_effectivePotential_order {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg) :
    ∀ q : MM.Pos ι,
      ChemLean.AIES.effectivePotential (mmPotential ff) U_sol q ≤
        ChemLean.AIES.effectivePotential (mmPotential ff) U_agg q :=
  ChemLean.AIES.effectivePotential_sol_le_agg (mmPotential ff) U_sol U_agg
    (bridgePremise_ordered hbridge)

/-- **Accessible-domain inclusion on the MM configuration space.**  Under the
bridge premise, for every cutoff `E`, `{q | V(q) + U_agg(q) ≤ E} ⊆ {q | V(q) ≤ E}`.

**MM 构型空间上的可达域包含。** 桥前提下对每个截断 `E` 有
`{q | V(q) + U_agg(q) ≤ E} ⊆ {q | V(q) ≤ E}`。 -/
lemma mm_accessibleDomain_subset {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg) (E : ℝ) :
    ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E ⊆
      ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E :=
  ChemLean.AIES.accessible_agg_subset_sol (mmPotential ff) U_sol U_agg
    (bridgePremise_ordered hbridge) E

/-- **Barrier monotonicity on the MM configuration space.**  For any funnel
`C`, cutoff `E`, reference `F_R`, and the left finiteness hypotheses, the
aggregate barrier is at least the solution barrier.

**MM 构型空间上的势垒单调性。** 对任意漏斗 `C`、截断 `E`、参考 `F_R` 及左
工件有限性假设，聚集势垒不小于溶液势垒。 -/
lemma mm_barrier_mono {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (C : Set (MM.Pos ι)) (E F_R : ℝ)
    (hbridge : bridgePremise U_sol U_agg)
    (hSolFinite : ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
      (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C)
    (hAggFinite : ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
      (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C) :
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C ≤
      ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C :=
  ChemLean.AIES.barrier_sol_le_agg (mmPotential ff) U_sol U_agg C E F_R
    (bridgePremise_ordered hbridge) hSolFinite hAggFinite

/-! ## Global minimizer: domain membership and finiteness discharge -/

/-- Under the bridge premise, a global minimizer `x` of the steric energy with
`U_sol(x) = U_agg(x) = 0` and `V(x) ≤ E` lies in both accessible sublevel
domains.

在桥前提下，若 `x` 是位阻能全局极小点、`U_sol(x) = U_agg(x) = 0` 且
`V(x) ≤ E`，则 `x` 属于两个可达子能级域。 -/
lemma mm_globalMin_mem_domains {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (x : MM.Pos ι) (C : Set (MM.Pos ι)) (E F_R : ℝ)
    (hx : ∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y)
    (hxC : x ∈ C) (hUsolx : U_sol x = 0) (hUaggx : U_agg x = 0)
    (hE : MM.stericEnergy ff x ≤ E) :
    x ∈ ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E ∧
      x ∈ ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E := by
  constructor
  · simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential, hUsolx,
      add_zero]
    exact hE
  · simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential, hUaggx,
      add_zero]
    exact hE

/-- Finiteness of the solution-side barrier for a global minimizer:
`x ∈ C` and `V(x) ≤ E` make `D_sol(E) ∩ C` nonempty, and the global
minimality of `x` bounds `V(q) - F_R` below by `V(x) - F_R`.

全局极小点处的溶液侧势垒有限性：`x ∈ C` 与 `V(x) ≤ E` 使 `D_sol(E) ∩ C`
非空，而 `x` 的全局极小性把 `V(q) - F_R` 从下方界住 `V(x) - F_R`。 -/
lemma mm_globalMin_sol_finite {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (x : MM.Pos ι) (C : Set (MM.Pos ι)) (E F_R : ℝ)
    (hx : ∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y)
    (hxC : x ∈ C) (hUsolx : U_sol x = 0) (hUaggx : U_agg x = 0)
    (hE : MM.stericEnergy ff x ≤ E) :
    ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
      (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C := by
  have hUsol_zero : ∀ q : MM.Pos ι, U_sol q = 0 := by
    intro q
    rw [bridgePremise_U_sol hbridge]
    rfl
  have hmem := (mm_globalMin_mem_domains ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE).1
  refine ⟨⟨x, hmem, hxC⟩, ?_⟩
  refine ⟨MM.stericEnergy ff x - F_R, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hVq : MM.stericEnergy ff x ≤ MM.stericEnergy ff q := hx q
  simp only [ChemLean.AIES.effectivePotential, mmPotential, hUsol_zero q]
  linarith

/-- Finiteness of the aggregate-side barrier for a global minimizer:
`U_agg ≥ 0` and global minimality of `x` bound `V(q) + U_agg(q) - F_R` below
by `V(x) - F_R`.

全局极小点处的聚集侧势垒有限性：`U_agg ≥ 0` 与 `x` 的全局极小性把
`V(q) + U_agg(q) - F_R` 从下方界住 `V(x) - F_R`。 -/
lemma mm_globalMin_agg_finite {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (x : MM.Pos ι) (C : Set (MM.Pos ι)) (E F_R : ℝ)
    (hx : ∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y)
    (hxC : x ∈ C) (hUsolx : U_sol x = 0) (hUaggx : U_agg x = 0)
    (hE : MM.stericEnergy ff x ≤ E) :
    ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
      (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C := by
  have hmem := (mm_globalMin_mem_domains ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE).2
  refine ⟨⟨x, hmem, hxC⟩, ?_⟩
  refine ⟨MM.stericEnergy ff x - F_R, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hVq : MM.stericEnergy ff x ≤ MM.stericEnergy ff q := hx q
  have hUq : 0 ≤ U_agg q := bridgePremise_nonneg hbridge q
  simp only [ChemLean.AIES.effectivePotential, mmPotential]
  linarith

/-- At a global minimizer `x ∈ C` with `U_sol(x) = 0`, the solution-side barrier
equals the minimized steric energy shifted by `F_R`: `B_sol(E) = V(x) - F_R`.

在全局极小点 `x ∈ C` 且 `U_sol(x) = 0` 处，溶液侧势垒等于平移后的极小位阻能：
`B_sol(E) = V(x) - F_R`。 -/
lemma mm_globalMin_barrier_sol_eq {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (x : MM.Pos ι) (C : Set (MM.Pos ι)) (E F_R : ℝ)
    (hx : ∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y)
    (hxC : x ∈ C) (hUsolx : U_sol x = 0) (hUaggx : U_agg x = 0)
    (hE : MM.stericEnergy ff x ≤ E) :
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C =
      ((MM.stericEnergy ff x - F_R : ℝ) : WithTop ℝ) := by
  have hUsol_zero : ∀ q : MM.Pos ι, U_sol q = 0 := by
    intro q
    rw [bridgePremise_U_sol hbridge]
    rfl
  have hmem := (mm_globalMin_mem_domains ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE).1
  have hbar := barrier_eq_of_min
    (F := ChemLean.AIES.effectivePotential (mmPotential ff) U_sol)
    (F_R := F_R)
    (D := ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E)
    (C := C) ⟨hmem, hxC⟩ ?_
  · calc
      ChemLean.AIES.barrier
          (ChemLean.AIES.effectivePotential (mmPotential ff) U_sol) F_R
          (ChemLean.AIES.accessibleDomain (mmPotential ff) U_sol E) C
          = ((ChemLean.AIES.effectivePotential (mmPotential ff) U_sol x - F_R :
              ℝ) : WithTop ℝ) := hbar
      _ = ((MM.stericEnergy ff x - F_R : ℝ) : WithTop ℝ) := by
            simp [ChemLean.AIES.effectivePotential, mmPotential, hUsol_zero x]
  · intro q hq
    have hVq : MM.stericEnergy ff x ≤ MM.stericEnergy ff q := hx q
    simp only [ChemLean.AIES.effectivePotential, mmPotential,
      hUsol_zero q, hUsol_zero x]
    linarith

/-- At a global minimizer `x ∈ C` with `U_agg(x) = 0` and `U_agg ≥ 0`, the
aggregate-side barrier equals `V(x) - F_R`.

在全局极小点 `x ∈ C` 且 `U_agg(x) = 0`、`U_agg ≥ 0` 处，聚集侧势垒同样等于
`V(x) - F_R`。 -/
lemma mm_globalMin_barrier_agg_eq {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (x : MM.Pos ι) (C : Set (MM.Pos ι)) (E F_R : ℝ)
    (hx : ∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y)
    (hxC : x ∈ C) (hUsolx : U_sol x = 0) (hUaggx : U_agg x = 0)
    (hE : MM.stericEnergy ff x ≤ E) :
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
        (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C =
      ((MM.stericEnergy ff x - F_R : ℝ) : WithTop ℝ) := by
  have hmem := (mm_globalMin_mem_domains ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE).2
  have hbar := barrier_eq_of_min
    (F := ChemLean.AIES.effectivePotential (mmPotential ff) U_agg)
    (F_R := F_R)
    (D := ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E)
    (C := C) ⟨hmem, hxC⟩ ?_
  · calc
      ChemLean.AIES.barrier
          (ChemLean.AIES.effectivePotential (mmPotential ff) U_agg) F_R
          (ChemLean.AIES.accessibleDomain (mmPotential ff) U_agg E) C
          = ((ChemLean.AIES.effectivePotential (mmPotential ff) U_agg x - F_R :
              ℝ) : WithTop ℝ) := hbar
      _ = ((MM.stericEnergy ff x - F_R : ℝ) : WithTop ℝ) := by
            simp [ChemLean.AIES.effectivePotential, mmPotential, hUaggx]
  · intro q hq
    have hVq : MM.stericEnergy ff x ≤ MM.stericEnergy ff q := hx q
    have hUq : 0 ≤ U_agg q := bridgePremise_nonneg hbridge q
    simp only [ChemLean.AIES.effectivePotential, mmPotential]
    linarith

/-- Bundled composition at a global minimizer: membership in both domains,
both finiteness conditions, and equality of both barriers to `V(x) - F_R`.

全局极小点处的打包组合：属于两个可达域、两个有限性条件成立、且两个势垒都等于
`V(x) - F_R`。 -/
lemma mm_globalMin_composition {ι : Type*} (ff : MM.ForceField ι)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (x : MM.Pos ι) (C : Set (MM.Pos ι)) (E F_R : ℝ)
    (hx : ∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y)
    (hxC : x ∈ C) (hUsolx : U_sol x = 0) (hUaggx : U_agg x = 0)
    (hE : MM.stericEnergy ff x ≤ E) :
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
          ((MM.stericEnergy ff x - F_R : ℝ) : WithTop ℝ) := by
  have hmem := mm_globalMin_mem_domains ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE
  have hsol := mm_globalMin_sol_finite ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE
  have hagg := mm_globalMin_agg_finite ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE
  have hbs := mm_globalMin_barrier_sol_eq ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE
  have hba := mm_globalMin_barrier_agg_eq ff U_sol U_agg hbridge x C E F_R
    hx hxC hUsolx hUaggx hE
  exact ⟨hmem.1, hmem.2, hsol, hagg, hbs, hba⟩

/-! ## Right-hand minimization and equilibrium results in relation vocabulary -/

/-- The right global-minimum theorem: a termwise-minimal configuration `x` is
a global minimizer of `MM.stericEnergy ff` and its steric energy is the sum of
the Lennard-Jones well depths.

右工件全局极小定理：逐项极小构型 `x` 是 `MM.stericEnergy ff` 的全局极小点，
其位阻能等于 LJ 井深之和。 -/
lemma mm_globalMin_of_termwise {ι : Type*} (ff : MM.ForceField ι) (x : MM.Pos ι)
    (hm : IsTermwiseMinimized ff x) :
    (∀ y : MM.Pos ι, MM.stericEnergy ff x ≤ MM.stericEnergy ff y) ∧
      MM.stericEnergy ff x =
        -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) :=
  MM.isGlobalMin_stericEnergy ff x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2

/-- The right equilibrium theorem: a termwise-minimal configuration is a global
minimizer and, under coordinate-slice differentiability, an equilibrium
geometry.

右工件平衡定理：逐项极小构型是全局极小点，且在坐标切片可导时为平衡几何构型。 -/
lemma mm_equilibrium_of_termwise {ι : Type*} [DecidableEq ι]
    (ff : MM.ForceField ι) (x : MM.Pos ι)
    (hm : IsTermwiseMinimized ff x) (hd : SliceDifferentiable ff x) :
    MM.IsEquilibriumGeometry ff x :=
  (MM.minimization_gives_equilibrium_geometry ff x
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 hd).2.2

/-- The nonnegative bond energy of any force field satisfies the bridge premise
with zero solution potential: `bridgePremise zeroPotential (MM.bondEnergy ff)`.

任意力场的非负键能和与零溶液势一起满足桥前提：
`bridgePremise zeroPotential (MM.bondEnergy ff)`。 -/
lemma bondEnergy_bridgePremise {ι : Type*} (ff : MM.ForceField ι) :
    bridgePremise (zeroPotential (ι := ι)) (MM.bondEnergy ff) :=
  ⟨rfl, fun q => MM.bondEnergy_nonneg ff q⟩

/-! ## Bundled primary relation theorem -/

/-- **Primary relation proof.**  Conditional composition of the left
monotonicity theorems with the right steric-energy minimization and
equilibrium theorems under the explicit bridge premise.

**主关系证明。** 在显式桥前提下，将左工件单调性定理与右工位阻能极小化及
平衡几何定理条件组合。 -/
theorem result {ι : Type*} [DecidableEq ι]
    (ff : MM.ForceField ι) (x : MM.Pos ι)
    (hm : IsTermwiseMinimized ff x) (hd : SliceDifferentiable ff x)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (C : Set (MM.Pos ι)) (E F_R : ℝ) :
    ResultStatement ff U_sol U_agg x C E F_R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mm_effectivePotential_order ff U_sol U_agg hbridge
  · exact mm_accessibleDomain_subset ff U_sol U_agg hbridge E
  · intro hSolFinite hAggFinite
    exact mm_barrier_mono ff U_sol U_agg C E F_R hbridge hSolFinite hAggFinite
  · intro hx hxC hUsolx hUaggx hE
    exact mm_globalMin_composition ff U_sol U_agg hbridge x C E F_R
      hx hxC hUsolx hUaggx hE
  · exact mm_equilibrium_of_termwise ff x hm hd

end ChemRelation
