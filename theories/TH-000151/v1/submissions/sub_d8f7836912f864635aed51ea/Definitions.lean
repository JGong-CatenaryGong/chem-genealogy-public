/-
  TH-000151 — Pólya–Burnside Orbit Counting and Chemical Isomer Enumeration
  Definitions module.

  This module fixes the mathematical objects named by the theory card.

  * `colourSmul` / `colourMulAction` — the induced action of the site-symmetry
    group `G` on the colourings `X → C` by precomposition with the inverse
    group element.  A colouring assigns one of `|C|` substituent types to every
    site.
  * `numOrbits` — the number `|Y/G|` of orbits of a finite `G`-set `Y`.
  * `fixedCard` — the number `|Fix_Y(g)|` of points fixed by `g`.
  * `numCycles` — the number of cycles of `g` on the site set `X`, realised as
    the number of orbits of the cyclic subgroup `⟨g⟩` (each orbit of `⟨g⟩` is
    one cycle of the permutation induced by `g`).
  * `orbitSizeOf` / `cycleCountOf` — the cycle-length statistics `c_j(g)`: the
    number of cycles of `g` of length `j`.
  * `cycleIndex` / `cycleIndexEval` — the cycle index
    `Z_G(t₁,…,tₙ) = |G|⁻¹ ∑_{g∈G} ∏_j t_j^{c_j(g)}` and its diagonal
    evaluation `t₁ = ⋯ = tₙ = m`.
  * `EnumerationData` — bundled enumeration datum reusing the shared kernel
    interface `ChemLean.Kernel.SymmetryAction`.

  理论卡 TH-000151 —— Pólya–Burnside 轨道计数与化学异构枚举，定义模块。

  本模块固定理论卡所命名的数学对象。

  * `colourSmul` / `colourMulAction` —— 位点对称群 `G` 通过“与群元素之逆复合”
    在着色 `X → C` 上诱导的作用；一个着色给每个位点指定 `|C|` 种取代基类型之一。
  * `numOrbits` —— 有限 `G`-集 `Y` 的轨道数 `|Y/G|`。
  * `fixedCard` —— `g` 在 `Y` 上的不动点数 `|Fix_Y(g)|`。
  * `numCycles` —— `g` 在位点集 `X` 上的循环数，实现为循环子群 `⟨g⟩` 的轨道数
    （`⟨g⟩` 的每个轨道恰是 `g` 所诱导置换的一个循环）。
  * `orbitSizeOf` / `cycleCountOf` —— 循环长度统计 `c_j(g)`：`g` 中长度为 `j`
    的循环数。
  * `cycleIndex` / `cycleIndexEval` —— 循环指标
    `Z_G(t₁,…,tₙ) = |G|⁻¹ ∑_{g∈G} ∏_j t_j^{c_j(g)}` 及其对角取值
    `t₁ = ⋯ = tₙ = m`。
  * `EnumerationData` —— 打包的枚举数据，复用共享 kernel 接口
    `ChemLean.Kernel.SymmetryAction`。
-/
import ChemLean.Kernel.Symmetry
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Burnside

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G]
variable {X : Type*} [MulAction G X] [Fintype X] [DecidableEq X]

/-- The action of `G` on colourings `X → C`: `g` sends `f` to `f ∘ (g⁻¹ • ·)`,
so that `g • f = f` exactly when `f` is constant on the cycles of `g`. -/
def colourSmul (C : Type*) (g : G) (f : X → C) : X → C := fun x => f (g⁻¹ • x)

instance colourMulAction (C : Type*) : MulAction G (X → C) where
  smul := colourSmul C
  one_smul f := by
    show colourSmul (X := X) C 1 f = f
    funext x
    simp only [colourSmul, inv_one, one_smul]
  mul_smul g h f := by
    show colourSmul (X := X) C (g * h) f = colourSmul (X := X) C g (colourSmul (X := X) C h f)
    funext x
    simp only [colourSmul, mul_inv_rev, mul_smul]

/-- The number `|Y/G|` of orbits of the action of `G` on a finite type `Y`. -/
noncomputable def numOrbits (G : Type*) [Group G] (Y : Type*) [MulAction G Y] [Fintype Y] : ℕ := by
  classical
  exact Fintype.card (Quotient (MulAction.orbitRel G Y))

/-- A canonical (noncomputable) finiteness instance for the fixed-point subtype. -/
noncomputable instance instFintypeFixedBy (Y : Type*) [Fintype Y] [MulAction G Y] (g : G) :
    Fintype (MulAction.fixedBy Y g) :=
  Fintype.ofFinite _

/-- A canonical (noncomputable) finiteness instance for orbits of a cyclic
subgroup. -/
noncomputable instance instFintypeOrbit (Y : Type*) [Fintype Y] [MulAction G Y] (g : G) (x : Y) :
    Fintype (MulAction.orbit (Subgroup.zpowers g) x) :=
  Fintype.ofFinite _

/-- The number `|Fix_Y(g)|` of points of `Y` fixed by `g`. -/
noncomputable def fixedCard (X : Type*) [MulAction G X] [Fintype X] (g : G) : ℕ := by
  classical
  exact Fintype.card (MulAction.fixedBy X g)

/-- The number of cycles of `g` acting on the site set `X`, realised as the
number of orbits of the cyclic subgroup `⟨g⟩`.  Each orbit of `⟨g⟩` is exactly
one cycle of the permutation induced by `g`, and the orbit cardinality is the
cycle length. -/
noncomputable def numCycles (X : Type*) [MulAction G X] [Fintype X] (g : G) : ℕ := by
  classical
  exact Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) X))

/-- The length of the cycle of `g` through a point `x`, i.e. the cardinality
of the `⟨g⟩`-orbit of `x`. -/
noncomputable def orbitCard (X : Type*) [MulAction G X] [Fintype X] (g : G) (x : X) : ℕ := by
  classical
  exact Fintype.card (MulAction.orbit (Subgroup.zpowers g) x)

/-- The length of the cycle of `g` through a point, as a function of the
`⟨g⟩`-orbit.  This is well defined because all points of one orbit lie on the
same cycle. -/
noncomputable def orbitSizeOf (X : Type*) [MulAction G X] [Fintype X] (g : G)
    (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) X)) : ℕ := by
  classical
  refine Quotient.lift (fun x : X => orbitCard X g x) ?_ q
  intro x y hxy
  unfold orbitCard
  have h : MulAction.orbit (Subgroup.zpowers g) x = MulAction.orbit (Subgroup.zpowers g) y := by
    rw [MulAction.orbit_eq_iff]
    exact (MulAction.orbitRel_apply (G := Subgroup.zpowers g) (α := X)).mp hxy
  exact Fintype.card_congr (Set.equivOfEq h)

/-- `c_j(g)`: the number of cycles of length `j` in the permutation of the site
set induced by `g`. -/
noncomputable def cycleCountOf (X : Type*) [MulAction G X] [Fintype X] (g : G) (j : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) X) // orbitSizeOf X g q = j}

/-- The cycle index of the action of `G` on the `n`-element site set `X`:
`Z_G(t₁,…,tₙ) = |G|⁻¹ ∑_{g∈G} ∏_{j=1}^{n} t_j^{c_j(g)}`. -/
noncomputable def cycleIndex (G : Type*) [Group G] [Fintype G] (X : Type*) [MulAction G X]
    [Fintype X] (t : ℕ → ℚ) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ *
    ∑ g : G, ∏ j ∈ Finset.Icc 1 (Fintype.card X), t j ^ cycleCountOf X g j

/-- The diagonal evaluation `Z_G(m,…,m)` of the cycle index, i.e. the
substitution `t_j = m` for every cycle length `j`. -/
noncomputable def cycleIndexEval (G : Type*) [Group G] [Fintype G] (X : Type*)
    [MulAction G X] [Fintype X] (m : ℚ) : ℚ :=
  cycleIndex G X (fun _ => m)

/-- Bundled chemical enumeration datum: a finite symmetry group `G` acting on a
finite site set `X`, together with a finite set `C` of substituent types.  The
symmetry action is recorded through the shared kernel interface
`ChemLean.Kernel.SymmetryAction`; the record carries no hidden mathematical
assumption beyond the typeclass data `Group G` and `MulAction G X`, and its
fields are readable by projection. -/
structure EnumerationData (G X C : Type*) [Group G] [MulAction G X] [Fintype G]
    [Fintype X] [Fintype C] where
  /-- The chosen finite symmetry action on the site set. -/
  symmetry : ChemLean.Kernel.SymmetryAction G X := {}

end Burnside
