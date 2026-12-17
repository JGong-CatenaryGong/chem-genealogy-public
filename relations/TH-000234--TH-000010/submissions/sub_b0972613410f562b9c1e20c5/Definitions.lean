/-
  Bridge definitions for the relation between

    TH-000234 (RIMCONF): Restriction of Intramolecular Motion by
      Accessible-Configuration Confinement, and
    TH-000010 (RACI): Restricted Access to Conical Intersection Mechanism.

  Candidate interface alignment.  RIMCONF supplies a geometric barrier
  `B(D) = inf_{q in D ∩ C} (F(q) - F_R)` together with an Arrhenius-type
  rate `k(D) = A exp(-B(D)/(k_B T))`.  RACI treats `B_access` as an abstract
  real access barrier and defines the shared-parameter nonradiative rate
  `k_nr = A_nr exp(-B_access/(k_B T))` and the quantum yield
  `Phi = k_r/(k_r + k_nr)`.

  The bridge below identifies the left-hand finite barrier values with the
  right-hand real barriers, and identifies the left-hand Arrhenius parameters
  `A`, `k_B`, `T` with the RACI shared parameters.  It also records the
  strict barrier increase `B_sol < B_agg` that RACI assumes but RIMCONF does
  not derive from domain inclusion alone.  All identifications are explicit
  fields, so `ChemRelation.Result` is conditional on them.

  候选接口对齐。RIMCONF 给出几何势垒 `B(D) = inf_{q ∈ D ∩ C}(F(q)-F_R)`
  与 Arrhenius 型速率 `k(D) = A exp(-B(D)/(k_B T))`；RACI 把 `B_access`
  视为抽象实数可达势垒，并定义共享参数下的非辐射速率
  `k_nr = A_nr exp(-B_access/(k_B T))` 与量子产额
  `Φ = k_r/(k_r + k_nr)`。

  下述桥把左侧有限势垒值与右侧实数势垒识别，并把左侧 Arrhenius 参数
  `A`、`k_B`、`T` 与 RACI 共享参数识别；同时记录 RACI 需要但 RIMCONF
  仅由域包含不能推出的严格势垒升高 `B_sol < B_agg`。所有识别均作为显式
  字段保留，因此 `ChemRelation.Result` 以这些字段为条件。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

open Classical

namespace ChemRelation

/-- **Explicit relation bridge.**  The left-hand model and right-hand shared
parameter group are aligned through:

* `sol_nonempty`, `agg_nonempty`: the funnel intersections are nonempty, so
  the left-hand `WithTop ℝ` barriers are finite when their domains lie in
  `Dsol`; the solution nonemptiness is implied by the aggregate one and
  `Dagg ⊆ Dsol`, but it is recorded explicitly because `Result` uses it;
* `Bsol`, `Bagg` and the two equality fields: the real access barriers are
  the left-hand finite barriers;
* `Bsol_lt_Bagg`: the strict barrier increase required by RACI (BP3);
* `A_eq`, `kB_eq`, `T_eq`: the left Arrhenius parameters are the RACI shared
  `A_nr`, `k_B`, `T` (BP1/BP2).

  **显式关系桥。** 左侧模型与右侧共享参数组通过下列字段对齐：漏斗交集非空；
  实数可达势垒等于左侧有限势垒（`Bsol_eq`、`Bagg_eq`）；RACI 要求的严格
  势垒升高（`Bsol_lt_Bagg`，BP3）；以及左侧 Arrhenius 参数与 RACI 共享的
  `A_nr`、`k_B`、`T` 相同（`A_eq`、`kB_eq`、`T_eq`，BP1/BP2）。 -/
structure AccessBridge {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T : ℝ) (p : RACI.SharedParams) where
  /-- The solution accessible domain meets the selected funnel. -/
  sol_nonempty : (M.Dsol ∩ M.C).Nonempty
  /-- The aggregate accessible domain meets the selected funnel. -/
  agg_nonempty : (M.Dagg ∩ M.C).Nonempty
  /-- The real access barrier in solution (BP2). -/
  Bsol : ℝ
  /-- The real access barrier in the aggregate (BP2). -/
  Bagg : ℝ
  /-- The left extended solution barrier is the finite real barrier `Bsol`. -/
  Bsol_eq : RIMCONF.domainBarrier M M.Dsol = (Bsol : WithTop ℝ)
  /-- The left extended aggregate barrier is the finite real barrier `Bagg`. -/
  Bagg_eq : RIMCONF.domainBarrier M M.Dagg = (Bagg : WithTop ℝ)
  /-- The strict barrier increase required by RACI (BP3). -/
  Bsol_lt_Bagg : Bsol < Bagg
  /-- The left Arrhenius prefactor is the RACI nonradiative prefactor (BP1). -/
  A_eq : A = p.Anr
  /-- The left Boltzmann constant is the RACI shared Boltzmann constant (BP1). -/
  kB_eq : kB = p.kB
  /-- The left temperature is the RACI shared temperature (BP1). -/
  T_eq : T = p.T

/-- **Bridge satisfiability / canonical construction.**  Given a nonempty
aggregate funnel intersection and a strict barrier increase already expressed
in the left-hand `WithTop ℝ` order, the left finite barriers yield real
numbers `Bsol`, `Bagg`, and the canonical bridge takes the left parameters
`A := p.Anr`, `kB := p.kB`, `T := p.T`.  This is the bridge used by the
non-vacuity witnesses and shows that the bridge fields are jointly satisfiable.

  **桥可满足性／典范构造。** 给定非空聚集体漏斗交集与左侧 `WithTop ℝ` 序中的
  严格势垒升高，左侧有限势垒给出实数 `Bsol`、`Bagg`，典范桥取
  `A := p.Anr`、`kB := p.kB`、`T := p.T`。该构造用于非空见证并表明桥字段
  可同时满足。 -/
noncomputable def canonicalAccessBridge {Q : Type*}
    (M : RIMCONF.ConfinementModel Q) (p : RACI.SharedParams)
    (hagg : (M.Dagg ∩ M.C).Nonempty)
    (hstrict : RIMCONF.domainBarrier M M.Dsol <
      RIMCONF.domainBarrier M M.Dagg) :
    AccessBridge M p.Anr p.kB p.T p := by
  have hsol : (M.Dsol ∩ M.C).Nonempty := by
    rcases hagg with ⟨q, hqD, hqC⟩
    exact ⟨q, M.Dagg_subset_Dsol hqD, hqC⟩
  have hBsol : RIMCONF.domainBarrier M M.Dsol ≠ ⊤ :=
    RIMCONF.barrier_finite_of_nonempty M (fun _ hx => hx) hsol
  have hBagg : RIMCONF.domainBarrier M M.Dagg ≠ ⊤ :=
    RIMCONF.barrier_finite_of_nonempty M M.Dagg_subset_Dsol hagg
  let Bsol : ℝ := Classical.choose (WithTop.ne_top_iff_exists.mp hBsol)
  have hBsol_eq : (Bsol : WithTop ℝ) = RIMCONF.domainBarrier M M.Dsol :=
    Classical.choose_spec (WithTop.ne_top_iff_exists.mp hBsol)
  let Bagg : ℝ := Classical.choose (WithTop.ne_top_iff_exists.mp hBagg)
  have hBagg_eq : (Bagg : WithTop ℝ) = RIMCONF.domainBarrier M M.Dagg :=
    Classical.choose_spec (WithTop.ne_top_iff_exists.mp hBagg)
  have hlt : Bsol < Bagg := by
    have hlt' : (Bsol : WithTop ℝ) < (Bagg : WithTop ℝ) := by
      rw [hBsol_eq, hBagg_eq]
      exact hstrict
    exact WithTop.coe_lt_coe.mp hlt'
  exact
    { sol_nonempty := hsol
      agg_nonempty := hagg
      Bsol := Bsol
      Bagg := Bagg
      Bsol_eq := hBsol_eq.symm
      Bagg_eq := hBagg_eq.symm
      Bsol_lt_Bagg := hlt
      A_eq := rfl
      kB_eq := rfl
      T_eq := rfl }

end ChemRelation
