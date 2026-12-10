/-
  Theory TH-000146 — Laue Symmetry and Reflection-Orbit Counting
  Proof module B: orbit–stabilizer counting and the Laue group.

  理论卡 TH-000146 —— 拉埃对称性与反射轨道计数
  证明模块 B：轨道-稳定子计数与拉埃群。

  Formalized assertions of the card:

  * `orbit_multiplicity`: `|O_G| · |Stab_G| = |G|` for the point-group orbit of
    a reflection `G`.
  * `orbit_card_eq_card_div_stabilizer`: `|O_G| = |G| / |Stab_G|`, the card's
    multiplicity formula.
  * `multiplicity_mul_stabilizer`, `multiplicity_dvd_card`,
    `stabilizerOrder_dvd_card`: the same statement in the arithmetic of
    reflection multiplicities and site-symmetry orders.
  * `orbit_subset_laue_orbit`, `friedel_mem_laue_orbit`: adding inversion
    enlarges the point-group orbit to the Laue orbit, and the Friedel mate
    `-G` always lies in it.
  * `laue_orbit_multiplicity`, `laue_group_card`,
    `laue_orbit_multiplicity_two`: the Laue group is `G × C₂` of order `2|G|`,
    and the same orbit–stabilizer count holds for it.
  * `laue_intensity_invariant`, `laue_intensity_const_on_orbit`: with real
    scattering factors the intensity is constant on the whole Laue orbit, so
    the Laue group is the symmetry of the diffraction pattern even when the
    space group lacks inversion.

  与理论卡的对应：

  * `orbit_multiplicity`：反射 `G` 的点群轨道满足 `|O_G| · |Stab_G| = |G|`。
  * `orbit_card_eq_card_div_stabilizer`：`|O_G| = |G| / |Stab_G|`，即卡片的
    多重性公式。
  * `multiplicity_mul_stabilizer`、`multiplicity_dvd_card`、
    `stabilizerOrder_dvd_card`：同一命题在反射多重性与位置对称群阶的算术形式。
  * `orbit_subset_laue_orbit`、`friedel_mem_laue_orbit`：加入反演把点群轨道
    扩大为拉埃轨道，且 Friedel 伴点 `-G` 总在其中。
  * `laue_orbit_multiplicity`、`laue_group_card`、
    `laue_orbit_multiplicity_two`：拉埃群为 `G × C₂`，阶为 `2|G|`，并有相同的
    轨道-稳定子计数。
  * `laue_intensity_invariant`、`laue_intensity_const_on_orbit`：实散射因子下
    强度在整个拉埃轨道上为常数，故即使空间群不含反演，拉埃群也是衍射图样的
    对称群。
-/
import Definitions
import Proofs.StructureFactor

namespace LAUE

open scoped BigOperators InnerProductSpace

noncomputable section

variable {G V : Type*} [Group G] [MulAction G V] [Fintype G]

/-! ### Orbit–stabilizer counting -/

/-- **Orbit–stabilizer count for a reflection.**  The point-group orbit and the
stabilizer of a reciprocal vector `v` satisfy
`|O_G| · |Stab_G(v)| = |G|`.

**反射的轨道-稳定子计数。** 倒易矢量 `v` 的点群轨道与稳定子满足
`|O_G| · |Stab_G(v)| = |G|`。 -/
theorem orbit_multiplicity (v : V) :
    Fintype.card (MulAction.orbit G v) * Fintype.card (MulAction.stabilizer G v) =
      Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G v

/-- **Reflection multiplicity formula.**  `|O_G| = |G| / |Stab_G(v)|`.

**反射多重性公式。** `|O_G| = |G| / |Stab_G(v)|`。 -/
theorem orbit_card_eq_card_div_stabilizer (v : V) :
    Fintype.card (MulAction.orbit G v) =
      Fintype.card G / Fintype.card (MulAction.stabilizer G v) := by
  haveI : Nonempty (MulAction.stabilizer G v) := ⟨⟨1, by simp⟩⟩
  exact Nat.eq_div_of_mul_eq_left Fintype.card_ne_zero (orbit_multiplicity v)

/-- The multiplicity of a reflection equals the cardinality of its orbit.

反射多重性等于轨道的基数。 -/
theorem multiplicity_eq_orbit_card (v : V) :
    reflectionMultiplicity (G := G) v = Fintype.card (MulAction.orbit G v) := rfl

/-- The site-symmetry order equals the cardinality of the stabilizer.

位置对称群阶等于稳定子的基数。 -/
theorem stabilizerOrder_eq_stabilizer_card (v : V) :
    stabilizerOrder (G := G) v = Fintype.card (MulAction.stabilizer G v) := rfl

/-- Multiplicity times site-symmetry order equals the group order.

多重性乘位置对称群阶等于群的阶。 -/
theorem multiplicity_mul_stabilizer (v : V) :
    reflectionMultiplicity (G := G) v * stabilizerOrder (G := G) v = Fintype.card G :=
  orbit_multiplicity v

/-- The multiplicity divides the group order.

多重性整除群的阶。 -/
theorem multiplicity_dvd_card (v : V) :
    reflectionMultiplicity (G := G) v ∣ Fintype.card G :=
  ⟨stabilizerOrder (G := G) v, (multiplicity_mul_stabilizer v).symm⟩

/-- The site-symmetry order divides the group order.

位置对称群阶整除群的阶。 -/
theorem stabilizerOrder_dvd_card (v : V) :
    stabilizerOrder (G := G) v ∣ Fintype.card G := by
  refine ⟨reflectionMultiplicity (G := G) v, ?_⟩
  rw [mul_comm]
  exact (multiplicity_mul_stabilizer v).symm

/-! ### The Laue group `G × C₂` -/

section Laue

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsPointGroupAction G V]

/-- The point-group orbit of a reflection is contained in its Laue orbit.

反射的点群轨道包含于其拉埃轨道。 -/
theorem orbit_subset_laue_orbit (v : V) :
    MulAction.orbit G v ⊆ MulAction.orbit (G × C2) v := by
  intro w hw
  obtain ⟨g, hg⟩ := hw
  refine ⟨(g, 1), ?_⟩
  rw [← hg]
  change (g : G) • ((1 : C2) • v) = g • v
  rw [c2_smul_one]

/-- **Friedel mate in the Laue orbit.**  Inversion sends `v` to `-v` inside the
Laue orbit, so the Laue orbit is inversion closed.

**拉埃轨道中的 Friedel 伴点。** 反演把 `v` 送到同一拉埃轨道中的 `-v`，故
拉埃轨道对反演封闭。 -/
theorem friedel_mem_laue_orbit (v : V) :
    -v ∈ MulAction.orbit (G × C2) v := by
  refine ⟨(1, Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
  change (1 : G) • (Multiplicative.ofAdd (1 : ZMod 2) • v) = -v
  rw [one_smul, c2_smul_gen]

/-- **Laue orbit–stabilizer count.**  The orbit and stabilizer of a reflection in
the Laue group satisfy `|O_Laue| · |Stab_Laue| = |G × C₂|`.

**拉埃轨道-稳定子计数。** 反射在拉埃群中的轨道与稳定子满足
`|O_Laue| · |Stab_Laue| = |G × C₂|`。 -/
theorem laue_orbit_multiplicity (v : V) :
    Fintype.card (MulAction.orbit (G × C2) v) *
        Fintype.card (MulAction.stabilizer (G × C2) v) =
      Fintype.card (G × C2) :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G × C2) v

/-- The Laue group has order `2 |G|`.

拉埃群的阶为 `2 |G|`。 -/
theorem laue_group_card :
    Fintype.card (G × C2) = 2 * Fintype.card G := by
  rw [Fintype.card_prod, Fintype.card_multiplicative]
  exact Nat.mul_comm _ _

/-- **Laue multiplicity formula.**  `|O_Laue| · |Stab_Laue| = 2 |G|`.

**拉埃多重性公式。** `|O_Laue| · |Stab_Laue| = 2 |G|`。 -/
theorem laue_orbit_multiplicity_two (v : V) :
    Fintype.card (MulAction.orbit (G × C2) v) *
        Fintype.card (MulAction.stabilizer (G × C2) v) =
      2 * Fintype.card G := by
  rw [laue_orbit_multiplicity, laue_group_card]

/-- **Laue intensity invariance.**  If the point group permutes the atoms and
the scattering factors are real, then every element of the Laue group
`G × C₂` preserves the reflection intensity.  This is the card's statement that
the point group extended by inversion determines the Laue symmetry of the
diffraction pattern, including the Friedel conjugation supplied by real
factors.

**拉埃强度不变性。** 若点群置换原子且散射因子为实数，则拉埃群 `G × C₂` 的
每个元素保持反射强度。这就是卡片所说：点群加入反演后确定衍射图样的拉埃
对称性，其中包含实因子提供的 Friedel 共轭。 -/
theorem laue_intensity_invariant {n : ℕ} (C : Crystal n V)
    (hperm : AtomPermuting (G := G) C) (hreal : RealScatteringFactors C)
    (p : G × C2) (v : V) : intensity C (p • v) = intensity C v := by
  obtain ⟨g, k⟩ := p
  have hk : k • v = v ∨ k • v = -v := by
    rcases c2_cases k with hk | hk
    · left; rw [hk]; exact c2_smul_one V v
    · right; rw [hk]; exact c2_smul_gen V v
  show intensity C (g • (k • v)) = intensity C v
  rcases hk with hk | hk
  · rw [hk, intensity_invariant C hperm g v]
  · rw [hk, intensity_invariant C hperm g (-v), friedel_intensity C hreal v]

/-- The reflection intensity is an invariant observable for the full Laue group
`G × C₂` in the sense of the shared kernel interface
`ChemLean.Kernel.IsInvariantObservable`.

反射强度在共享 kernel 接口 `ChemLean.Kernel.IsInvariantObservable` 意义下是
整个拉埃群 `G × C₂` 的不变可观测量。 -/
theorem laue_intensity_isInvariantObservable {n : ℕ} (C : Crystal n V)
    (hperm : AtomPermuting (G := G) C) (hreal : RealScatteringFactors C) :
    ChemLean.Kernel.IsInvariantObservable (G := G × C2) (X := V)
      (fun v => intensity C v) :=
  fun p v => laue_intensity_invariant C hperm hreal p v

/-- **Constant intensity on a Laue orbit.**  All reflections in the Laue orbit
of `G` (the point-group orbit together with its Friedel mates) carry the same
intensity.

**拉埃轨道上的常强度。** 拉埃轨道（点群轨道及其 Friedel 伴点）中所有反射
具有相同强度。 -/
theorem laue_intensity_const_on_orbit {n : ℕ} (C : Crystal n V)
    (hperm : AtomPermuting (G := G) C) (hreal : RealScatteringFactors C)
    {v w : V} (hw : w ∈ MulAction.orbit (G × C2) v) :
    intensity C w = intensity C v := by
  obtain ⟨p, hp⟩ := hw
  rw [← hp]
  exact laue_intensity_invariant C hperm hreal p v

end Laue

end

end LAUE
