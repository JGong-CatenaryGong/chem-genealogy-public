/-
  Theory TH-000146 — Laue Symmetry and Reflection-Orbit Counting
  Statements module: the theory card's assertions as machine-checked theorems.

  理论卡 TH-000146 —— 拉埃对称性与反射轨道计数
  陈述模块：理论卡断言作为机器可检验定理。

  Mapping from the card to Lean declarations:

  * "for every `Q ∈ G` with real atomic scattering factors,
    `F(Q𝐆) = F(𝐆)`" → `card_structureFactor_invariant`.
  * "hence `I(Q𝐆) = I(𝐆)`" → `card_intensity_invariant`, and
    `card_intensity_on_orbit` for the whole orbit.
  * "the orbit size is `|O_𝐆| = |G| / |Stab_G(𝐆)|`" →
    `card_orbit_stabilizer_formula`, with the divisibility consequences
    `card_multiplicity_dvd_card` and `card_stabilizerOrder_dvd_card`.
  * "the point group extended by inversion determines the Laue group" →
    `card_laue_orbit_formula` and `card_laue_group_order`.
  * "Friedel conjugation supplies intensity inversion even when inversion is
    absent from the space group" → `card_friedel_structureFactor`,
    `card_friedel_intensity` and `card_friedel_in_laue_orbit`.
  * "intensity is constant on the Laue orbit, so the Laue group is the
    symmetry of the diffraction pattern" → `card_laue_intensity_invariance`.
  * "the statement counts geometrically equivalent reflections, not
    necessarily data with identical anomalous contrasts" →
    `card_real_factor_necessary`: without real factors Friedel intensity
    symmetry can fail.

  与理论卡的映射：

  * “对任意 `Q ∈ G` 与实原子散射因子，`F(Q𝐆) = F(𝐆)`” →
    `card_structureFactor_invariant`。
  * “故 `I(Q𝐆) = I(𝐆)`” → `card_intensity_invariant`，以及整个轨道上的
    `card_intensity_on_orbit`。
  * “轨道大小为 `|O_𝐆| = |G| / |Stab_G(𝐆)|`” → `card_orbit_stabilizer_formula`，
    以及整除推论 `card_multiplicity_dvd_card`、`card_stabilizerOrder_dvd_card`。
  * “点群加入反演后确定拉埃群” → `card_laue_orbit_formula` 与
    `card_laue_group_order`。
  * “即使空间群不含反演，Friedel 共轭也提供强度反演对称” →
    `card_friedel_structureFactor`、`card_friedel_intensity` 与
    `card_friedel_in_laue_orbit`。
  * “强度在拉埃轨道上为常数，故拉埃群是衍射图样的对称群” →
    `card_laue_intensity_invariance`。
  * “这里计数的是几何等价反射，并不意味着具有相同反常散射对比度” →
    `card_real_factor_necessary`：没有实因子时 Friedel 强度对称可能失效。
-/
import Proofs

namespace LAUE

open scoped BigOperators InnerProductSpace

noncomputable section

/-! ### Structure-factor and intensity invariance -/

/-- **Card statement (structure factor).**  If a point operation `Q` permutes
the atoms and all atomic scattering factors are real, then
`F(Q · 𝐆) = F(𝐆)` for every reciprocal vector `𝐆`.

**卡片陈述（结构因子）。** 若点操作 `Q` 置换原子且所有原子散射因子为实数，
则对任意倒易矢量 `𝐆` 有 `F(Q · 𝐆) = F(𝐆)`。 -/
theorem card_structureFactor_invariant {G V : Type*} [Group G] [MulAction G V]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]
    {n : ℕ} (C : Crystal n V) (Q : G) (v : V) (h : PermutesAtoms C Q) :
    structureFactor C (Q • v) = structureFactor C v :=
  structureFactor_smul_of_permutes C Q v h

/-- **Card statement (intensity).**  Under the same hypotheses,
`I(Q · 𝐆) = I(𝐆)`.

**卡片陈述（强度）。** 在相同假设下 `I(Q · 𝐆) = I(𝐆)`。 -/
theorem card_intensity_invariant {G V : Type*} [Group G] [MulAction G V]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]
    {n : ℕ} (C : Crystal n V) (Q : G) (v : V) (h : PermutesAtoms C Q) :
    intensity C (Q • v) = intensity C v :=
  intensity_smul_of_permutes C Q v h

/-- **Card statement (orbit intensity).**  Every reflection in the orbit of
`𝐆` has the same intensity as `𝐆`.

**卡片陈述（轨道强度）。** 轨道中每个反射与 `𝐆` 的强度相同。 -/
theorem card_intensity_on_orbit {G V : Type*} [Group G] [MulAction G V]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]
    {n : ℕ} (C : Crystal n V) (h : AtomPermuting (G := G) C) {v w : V}
    (hw : w ∈ reflectionOrbit (G := G) v) :
    intensity C w = intensity C v :=
  intensity_const_on_orbit C h hw

/-! ### Orbit–stabilizer counting -/

/-- **Card statement (orbit size).**  For a reflection `𝐆`,
`|O_𝐆| = |G| / |Stab_G(𝐆)|`, where `Stab_G(𝐆) = {Q ∈ G : Q𝐆 = 𝐆}`.

**卡片陈述（轨道大小）。** 对反射 `𝐆`，`|O_𝐆| = |G| / |Stab_G(𝐆)|`，其中
`Stab_G(𝐆) = {Q ∈ G : Q𝐆 = 𝐆}`。 -/
theorem card_orbit_stabilizer_formula {G V : Type*} [Group G] [MulAction G V]
    [Fintype G] (v : V) :
    Fintype.card (MulAction.orbit G v) =
      Fintype.card G / Fintype.card (MulAction.stabilizer G v) :=
  orbit_card_eq_card_div_stabilizer v

/-- **Card statement (multiplicity divides the group order).**  The reflection
multiplicity and the site-symmetry order both divide `|G|`.

**卡片陈述（多重性整除群阶）。** 反射多重性与位置对称群阶都整除 `|G|`。 -/
theorem card_multiplicity_dvd_card {G V : Type*} [Group G] [MulAction G V]
    [Fintype G] (v : V) :
    reflectionMultiplicity (G := G) v ∣ Fintype.card G :=
  multiplicity_dvd_card v

/-- The site-symmetry order divides the group order.

位置对称群阶整除群阶。 -/
theorem card_stabilizerOrder_dvd_card {G V : Type*} [Group G] [MulAction G V]
    [Fintype G] (v : V) :
    stabilizerOrder (G := G) v ∣ Fintype.card G :=
  stabilizerOrder_dvd_card v

/-! ### The Laue group and Friedel conjugation -/

/-- **Card statement (Friedel structure factor).**  With real atomic scattering
factors, `F(-𝐆) = conj F(𝐆)`, even when inversion is absent from the space
group.

**卡片陈述（Friedel 结构因子）。** 实原子散射因子下 `F(-𝐆) = conj F(𝐆)`，
即使空间群不含反演。 -/
theorem card_friedel_structureFactor {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} (C : Crystal n V)
    (hreal : RealScatteringFactors C) (v : V) :
    structureFactor C (-v) = starRingEnd ℂ (structureFactor C v) :=
  friedel_structureFactor C hreal v

/-- **Card statement (Friedel intensity).**  With real atomic scattering
factors, `I(-𝐆) = I(𝐆)`.

**卡片陈述（Friedel 强度）。** 实原子散射因子下 `I(-𝐆) = I(𝐆)`。 -/
theorem card_friedel_intensity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} (C : Crystal n V)
    (hreal : RealScatteringFactors C) (v : V) :
    intensity C (-v) = intensity C v :=
  friedel_intensity C hreal v

/-- **Card statement (Friedel mate in the Laue orbit).**  In the Laue group
`G × C₂`, the Friedel mate `-𝐆` lies in the same orbit as `𝐆`.

**卡片陈述（拉埃轨道中的 Friedel 伴点）。** 在拉埃群 `G × C₂` 中，Friedel
伴点 `-𝐆` 与 `𝐆` 同轨道。 -/
theorem card_friedel_in_laue_orbit {G V : Type*} [Group G] [MulAction G V]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]
    [Fintype G] (v : V) :
    -v ∈ MulAction.orbit (G × C2) v :=
  friedel_mem_laue_orbit v

/-- **Card statement (Laue group order).**  The Laue group obtained by extending
the point group by inversion has order `2 |G|`.

**卡片陈述（拉埃群阶）。** 点群加入反演得到的拉埃群阶为 `2 |G|`。 -/
theorem card_laue_group_order {G V : Type*} [Group G] [MulAction G V]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]
    [Fintype G] : Fintype.card (G × C2) = 2 * Fintype.card G :=
  laue_group_card

/-- **Card statement (Laue orbit count).**  The Laue orbit and stabilizer of a
reflection satisfy `|O_Laue| · |Stab_Laue| = 2 |G|`.

**卡片陈述（拉埃轨道计数）。** 反射的拉埃轨道与稳定子满足
`|O_Laue| · |Stab_Laue| = 2 |G|`。 -/
theorem card_laue_orbit_formula {G V : Type*} [Group G] [MulAction G V]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]
    [Fintype G] (v : V) :
    Fintype.card (MulAction.orbit (G × C2) v) *
        Fintype.card (MulAction.stabilizer (G × C2) v) =
      2 * Fintype.card G :=
  laue_orbit_multiplicity_two v

/-- **Card statement (Laue intensity invariance).**  With real atomic scattering
factors, the whole Laue group `G × C₂` preserves the reflection intensity, so
the Laue group is a symmetry of the diffraction pattern.

**卡片陈述（拉埃强度不变性）。** 实原子散射因子下，整个拉埃群 `G × C₂` 保持
反射强度，故拉埃群是衍射图样的对称群。 -/
theorem card_laue_intensity_invariance {G V : Type*} [Group G] [MulAction G V]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]
    [Fintype G] {n : ℕ} (C : Crystal n V) (hperm : AtomPermuting (G := G) C)
    (hreal : RealScatteringFactors C) (p : G × C2) (v : V) :
    intensity C (p • v) = intensity C v :=
  laue_intensity_invariant C hperm hreal p v

/-- **Card statement (real factors are essential).**  The intensity count is a
statement about geometrically equivalent reflections with real scattering
factors; for anomalous (non-real) factors the Friedel intensity symmetry can
fail.

**卡片陈述（实因子不可省）。** 强度计数是关于实散射因子下几何等价反射的
陈述；对反常（非实）因子，Friedel 强度对称可以失效。 -/
theorem card_real_factor_necessary :
    intensity complexFactorCrystal (1 : ℝ) ≠
      intensity complexFactorCrystal (-1 : ℝ) :=
  friedel_intensity_fails_for_complex_factors

end

end LAUE
