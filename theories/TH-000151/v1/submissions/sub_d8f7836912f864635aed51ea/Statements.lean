/-
  TH-000151 — Pólya–Burnside Orbit Counting and Chemical Isomer Enumeration
  Statements module.

  This module states the theory card's claims in Lean form:

  * `burnside_orbitCount` — the orbit-count identity
    `|X/G| · |G| = ∑_{g∈G} |Fix_X(g)|`, and its rational form
    `burnside_orbitCount_rat` matching the card's `|G|⁻¹ ∑_g |Fix_X(g)|`.
  * `cycleIndexEval_eq` — evaluating the cycle index on the diagonal
    `t₁ = ⋯ = tₙ = m` gives `|G|⁻¹ ∑_g m^{#cycles(g)}`.
  * `cycleIndex_counts_colourings` — for `m` independent substituent types
    assigned to every site, the number of inequivalent configurations equals
    the cycle-index value `Z_G(m,…,m)`.
  * `polya_burnside_m_colours` — the `Fin m`-substituent specialisation.
  * `EnumerationData.count_eq_cycleIndexEval` — the unpacks the bundled kernel
    `SymmetryAction` interface.
  * non-vacuity / non-triviality checks: `Z_G(1) = 1` (one colour gives one
    configuration class), `Z_G(0) = 0` for non-empty site sets (no colouring at
    all), and the identity element's fixed colouring count `m^{|X|}`.

  理论卡 TH-000151 —— Pólya–Burnside 轨道计数与化学异构枚举，陈述模块。

  本模块以 Lean 形式陈述理论卡的主张：

  * `burnside_orbitCount` —— 轨道计数恒等式
    `|X/G| · |G| = ∑_{g∈G} |Fix_X(g)|`，以及匹配卡片 `|G|⁻¹ ∑_g |Fix_X(g)|`
    形式的有理数形式 `burnside_orbitCount_rat`。
  * `cycleIndexEval_eq` —— 在对角线 `t₁ = ⋯ = tₙ = m` 上取值得到
    `|G|⁻¹ ∑_g m^{#cycles(g)}`。
  * `cycleIndex_counts_colourings` —— 当每个位点可独立赋予 `m` 种取代基类型时，
    不等价构型数等于循环指标值 `Z_G(m,…,m)`。
  * `polya_burnside_m_colours` —— `Fin m` 个取代基类型的特化。
  * `EnumerationData.count_eq_cycleIndexEval` —— 解包打包的 kernel
    `SymmetryAction` 接口。
  * 非空性/非平凡性检查：`Z_G(1) = 1`（单色给出唯一的构型类）、非空位点集时
    `Z_G(0) = 0`（没有任何着色），以及恒等元的不动着色数 `m^{|X|}`。
-/
import Proofs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Burnside

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G]
variable {X : Type*} [MulAction G X] [Fintype X] [DecidableEq X]

/-! ## Burnside's orbit-count formula -/

/-- **Burnside's lemma** in division-free form: the number of orbits times the
order of the group equals the sum over `g` of the number of points fixed by
`g`. -/
theorem burnside_orbitCount :
    numOrbits G X * Fintype.card G = ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
  classical
  show Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G
      = ∑ g : G, Fintype.card (MulAction.fixedBy X g)
  exact (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)).symm

/-- **Burnside's lemma** in the card's rational form:
`|X/G| = |G|⁻¹ ∑_{g∈G} |Fix_X(g)|`. -/
theorem burnside_orbitCount_rat :
    (numOrbits G X : ℚ) =
      (Fintype.card G : ℚ)⁻¹ * ∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ) := by
  classical
  have hG : (Fintype.card G : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast hpos.ne'
  have hnat := burnside_orbitCount (G := G) (X := X)
  have hq : (numOrbits G X : ℚ) * (Fintype.card G : ℚ)
      = ∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ) := by
    calc (numOrbits G X : ℚ) * (Fintype.card G : ℚ)
        = ((numOrbits G X * Fintype.card G : ℕ) : ℚ) := by push_cast; ring
      _ = ((∑ g : G, Fintype.card (MulAction.fixedBy X g) : ℕ) : ℚ) := by rw [hnat]
      _ = ∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ) := by rw [Nat.cast_sum]
  field_simp [hG]
  exact hq

/-! ## The cycle index and the substitution `t_j = m` -/

/-- Evaluating the cycle index on the diagonal `t₁ = ⋯ = tₙ = m` collapses the
product over cycle lengths to `m` raised to the total number of cycles. -/
theorem cycleIndexEval_eq (X : Type*) [MulAction G X] [Fintype X] [DecidableEq X] (m : ℚ) :
    cycleIndexEval G X m = (Fintype.card G : ℚ)⁻¹ * ∑ g : G, m ^ numCycles X g := by
  show (Fintype.card G : ℚ)⁻¹ *
      ∑ g : G, ∏ j ∈ Finset.Icc 1 (Fintype.card X), m ^ cycleCountOf X g j
    = (Fintype.card G : ℚ)⁻¹ * ∑ g : G, m ^ numCycles X g
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact prod_pow_cycleCountOf (G := G) X g m

/-- **Pólya–Burnside enumeration.**  If every one of the `n` sites is
independently assigned one of `|C|` colours or substituent types, the number of
inequivalent configurations is the cycle-index value `Z_G(m,…,m)` with
`m = |C|`. -/
theorem cycleIndex_counts_colourings (X : Type*) [MulAction G X] [Fintype X] [DecidableEq X]
    (C : Type*) [Fintype C] :
    (numOrbits G (X → C) : ℚ) = cycleIndexEval G X (Fintype.card C) := by
  classical
  have hG : (Fintype.card G : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast hpos.ne'
  have hnat := colouring_burnside (G := G) X C
  have hq : (numOrbits G (X → C) : ℚ) * (Fintype.card G : ℚ)
      = ∑ g : G, (Fintype.card C : ℚ) ^ numCycles X g := by
    calc (numOrbits G (X → C) : ℚ) * (Fintype.card G : ℚ)
        = ((numOrbits G (X → C) * Fintype.card G : ℕ) : ℚ) := by push_cast; ring
      _ = ((∑ g : G, Fintype.card C ^ numCycles X g : ℕ) : ℚ) := by rw [hnat]
      _ = ∑ g : G, (Fintype.card C : ℚ) ^ numCycles X g := by
          rw [Nat.cast_sum]
          simp only [Nat.cast_pow]
  rw [cycleIndexEval_eq (G := G) X (Fintype.card C)]
  field_simp [hG]
  exact hq

/-- The `m`-substituent specialisation of Pólya–Burnside enumeration: with the
substituent set `Fin m`, the number of inequivalent configurations is
`Z_G(m,…,m)`. -/
theorem polya_burnside_m_colours (X : Type*) [MulAction G X] [Fintype X] [DecidableEq X]
    (m : ℕ) :
    (numOrbits G (X → Fin m) : ℚ) = cycleIndexEval G X (m : ℚ) := by
  have h := cycleIndex_counts_colourings (G := G) X (Fin m)
  simpa using h

/-! ## The bundled kernel interface -/

/-- The configuration count of the bundled enumeration problem. -/
noncomputable def EnumerationData.count {C : Type*} [Fintype C]
    (D : EnumerationData G X C) : ℕ :=
  numOrbits G (X → C)

/-- Unpacking theorem for the bundled kernel `SymmetryAction` interface: the
configuration count of a bundled enumeration problem is the cycle-index value. -/
theorem EnumerationData.count_eq_cycleIndexEval {C : Type*} [Fintype C]
    (D : EnumerationData G X C) :
    (D.count : ℚ) = cycleIndexEval G X (Fintype.card C) :=
  cycleIndex_counts_colourings (G := G) X C

/-! ## Non-vacuity and non-triviality checks -/

/-- Non-triviality check: with a single colour the cycle index takes the value
`1`, i.e. there is exactly one configuration class. -/
theorem cycleIndexEval_one (X : Type*) [MulAction G X] [Fintype X] [DecidableEq X] :
    cycleIndexEval G X 1 = 1 := by
  classical
  rw [cycleIndexEval_eq (G := G) X 1]
  have hsum : (∑ g : G, (1 : ℚ) ^ numCycles X g) = (Fintype.card G : ℚ) := by
    simp
  rw [hsum]
  have hG : (Fintype.card G : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast hpos.ne'
  field_simp

/-- Non-triviality check: with one colour there is exactly one inequivalent
configuration, so the enumeration theorem is not vacuous at `m = 1`. -/
theorem numOrbits_fin_one (X : Type*) [MulAction G X] [Fintype X] [DecidableEq X] :
    numOrbits G (X → Fin 1) = 1 := by
  have h := polya_burnside_m_colours (G := G) X 1
  have h1 : ((1 : ℕ) : ℚ) = 1 := by norm_num
  rw [h1, cycleIndexEval_one (G := G) X] at h
  exact_mod_cast h

/-- Non-triviality check: on a non-empty site set and with no available colour,
the cycle index vanishes, matching the absence of configurations. -/
theorem cycleIndexEval_zero (X : Type*) [Nonempty X] [MulAction G X] [Fintype X]
    [DecidableEq X] :
    cycleIndexEval G X 0 = 0 := by
  classical
  rw [cycleIndexEval_eq (G := G) X 0]
  have hzero : (∑ g : G, (0 : ℚ) ^ numCycles X g) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    have hpos : 0 < numCycles X g := by
      have hne : Nonempty (Quotient (MulAction.orbitRel (Subgroup.zpowers g) X)) :=
        ⟨Quotient.mk _ (Classical.choice ‹Nonempty X›)⟩
      exact Fintype.card_pos_iff.mpr hne
    exact zero_pow hpos.ne'
  rw [hzero, mul_zero]

/-- Non-triviality check: with no available colour and a non-empty site set
there is no configuration at all, so the number of orbits is `0`; this is the
`m = 0` boundary case of the enumeration theorem. -/
theorem numOrbits_fin_zero (X : Type*) [Nonempty X] [MulAction G X] [Fintype X]
    [DecidableEq X] :
    numOrbits G (X → Fin 0) = 0 := by
  have h := polya_burnside_m_colours (G := G) X 0
  have h0 : ((0 : ℕ) : ℚ) = 0 := by norm_num
  rw [h0, cycleIndexEval_zero (G := G) X] at h
  exact_mod_cast h

/-- Non-triviality check: a colouring fixed by the identity is any colouring at
all, so the fixed-point count is `m^{|X|}`; this instantiates
`card_fixedBy_colour` at `g = 1`. -/
theorem card_fixedBy_one (X : Type*) [MulAction G X] [Fintype X] [DecidableEq X]
    (C : Type*) [Fintype C] :
    Fintype.card (MulAction.fixedBy (X → C) (1 : G)) = Fintype.card C ^ Fintype.card X := by
  rw [card_fixedBy_colour (G := G) X 1 C, numCycles_one (G := G) X]

end Burnside
