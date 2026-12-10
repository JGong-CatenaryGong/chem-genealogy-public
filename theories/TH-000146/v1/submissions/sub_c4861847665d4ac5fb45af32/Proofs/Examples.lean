/-
  Theory TH-000146 — Laue Symmetry and Reflection-Orbit Counting
  Proof module C: concrete models and non-vacuity checks.

  理论卡 TH-000146 —— 拉埃对称性与反射轨道计数
  证明模块 C：具体模型与非空性检查。

  This module instantiates the abstract interface on the one-dimensional
  reciprocal line `V = ℝ` with the two-element inversion group `C₂`:

  * `instPointGroupActionC2Real`: `C₂` acts on `ℝ` by real-linear isometries,
    so the point-group interface is inhabited.
  * `symmetricCrystal`: two atoms at `±1` with real factors; inversion really
    permutes the atoms (`symmetric_permutes_gen` uses the swap `0 ↔ 1`, not the
    identity), and the Laue intensity invariance is instantiated on it.
  * `asymmetricCrystal`: two atoms at `0` and `1/3` with real factors; it has
    no inversion center (`asymmetric_no_inversion_center`), yet Friedel's law
    still gives `I(-1) = I(1)` (`asymmetric_friedel_intensity`).
  * `c2_orbit_one_card`, `c2_orbit_zero_card`: the orbit–stabilizer count is
    computed on a free orbit (`1`, stabilizer trivial, orbit size `2`) and on a
    fixed point (`0`, stabilizer everything, orbit size `1`).
  * `c2_laue_orbit_multiplicity`: the Laue count on `C₂ × C₂`.

  本模块在一维倒易直线 `V = ℝ` 与二元反演群 `C₂` 上实例化抽象接口：

  * `instPointGroupActionC2Real`：`C₂` 通过实线性等距变换作用于 `ℝ`，故点群
    接口非空。
  * `symmetricCrystal`：`±1` 处两个实因子原子；反演确实置换原子
    （`symmetric_permutes_gen` 用交换 `0 ↔ 1` 而非恒等），并在其上实例化拉埃
    强度不变性。
  * `asymmetricCrystal`：`0` 与 `1/3` 处两个实因子原子；它没有反演中心
    （`asymmetric_no_inversion_center`），但 Friedel 定律仍给出
    `I(-1) = I(1)`（`asymmetric_friedel_intensity`）。
  * `c2_orbit_one_card`、`c2_orbit_zero_card`：在自由轨道（`1`，稳定子平凡，
    轨道大小 `2`）与不动点（`0`，稳定子为全群，轨道大小 `1`）上计算
    轨道-稳定子计数。
  * `c2_laue_orbit_multiplicity`：`C₂ × C₂` 上的拉埃计数。
-/
import Proofs.Orbit

namespace LAUE

open scoped BigOperators InnerProductSpace

noncomputable section

/-! ### The inversion group acting on the reciprocal line -/

/-- `C₂` acts on `ℝ` by real-linear isometries (identity and negation).

`C₂` 通过实线性等距变换作用于 `ℝ`（恒等与取负）。 -/
instance instPointGroupActionC2Real : IsPointGroupAction C2 ℝ where
  exists_isometry k := by
    rcases c2_cases k with hk | hk
    · refine ⟨LinearIsometryEquiv.refl ℝ ℝ, ?_⟩
      intro v
      rw [hk]
      exact c2_smul_one ℝ v
    · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
      intro v
      rw [hk]
      rw [c2_smul_gen]
      simp [LinearIsometryEquiv.coe_neg]

/-- Any element of `C₂` annihilates the origin.  `C₂` 的任何元素都把原点映为原点。 -/
lemma c2_smul_zero (k : C2) : k • (0 : ℝ) = 0 := by
  rcases c2_cases k with hk | hk
  · rw [hk]; exact c2_smul_one ℝ 0
  · rw [hk, c2_smul_gen]; simp

/-! ### A crystal with inversion symmetry -/

/-- Two atoms at `+1` and `-1` with unit real scattering factors.

`+1` 与 `-1` 处两个原子，实散射因子均为 1。 -/
def symmetricCrystal : Crystal 2 ℝ where
  pos j := if j = 0 then 1 else -1
  f _ := 1

/-- The scattering factors of `symmetricCrystal` are real.

`symmetricCrystal` 的散射因子为实数。 -/
theorem symmetric_realFactors : RealScatteringFactors symmetricCrystal := by
  intro j
  fin_cases j <;> simp [symmetricCrystal]

/-- Inversion really permutes the atoms of `symmetricCrystal`: the witnessing
permutation is the swap `0 ↔ 1`, not the identity.

反演确实置换 `symmetricCrystal` 的原子：见证置换是交换 `0 ↔ 1`，而非恒等。 -/
theorem symmetric_permutes_gen :
    PermutesAtoms symmetricCrystal (Multiplicative.ofAdd (1 : ZMod 2)) := by
  refine ⟨Equiv.swap 0 1, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [symmetricCrystal, c2_smul_gen]
  · intro j
    fin_cases j <;> simp [symmetricCrystal]

/-- Every element of `C₂` permutes the atoms of `symmetricCrystal`.

`C₂` 的每个元素都置换 `symmetricCrystal` 的原子。 -/
theorem symmetric_atomPermuting : AtomPermuting (G := C2) symmetricCrystal := by
  intro g
  rcases c2_cases g with hg | hg
  · rw [hg]
    refine ⟨Equiv.refl (Fin 2), ?_, ?_⟩
    · intro j
      rw [c2_smul_one]
      rfl
    · intro j; rfl
  · rw [hg]
    exact symmetric_permutes_gen

/-- Laue intensity invariance instantiated on `symmetricCrystal`: every element
of `C₂ × C₂`, including inversion, preserves the reflection intensity.

在 `symmetricCrystal` 上实例化的拉埃强度不变性：`C₂ × C₂` 的每个元素（包括
反演）都保持反射强度。 -/
theorem symmetric_laue_intensity_invariant (p : C2 × C2) (v : ℝ) :
    intensity symmetricCrystal (p • v) = intensity symmetricCrystal v :=
  laue_intensity_invariant symmetricCrystal symmetric_atomPermuting
    symmetric_realFactors p v

/-! ### A crystal without an inversion center -/

/-- Two atoms at `0` and `1/3` with real scattering factors `1` and `2`; the
atom set is not symmetric under inversion about the origin.

`0` 与 `1/3` 处两个原子，实散射因子为 `1` 与 `2`；原子集合关于原点反演
不对称。 -/
def asymmetricCrystal : Crystal 2 ℝ where
  pos j := if j = 0 then 0 else 1 / 3
  f j := if j = 0 then 1 else 2

/-- `asymmetricCrystal` has no inversion center: no atom is mapped onto the
partner of the atom at `1`.

`asymmetricCrystal` 没有反演中心：没有原子能映到 `1` 处原子的反演伴点。 -/
theorem asymmetric_no_inversion_center :
    ¬ (∀ j : Fin 2, ∃ k : Fin 2, asymmetricCrystal.pos k = -asymmetricCrystal.pos j) := by
  intro h
  obtain ⟨k, hk⟩ := h 1
  fin_cases k <;> simp [asymmetricCrystal] at hk
  norm_num at hk

/-- The scattering factors of `asymmetricCrystal` are real.

`asymmetricCrystal` 的散射因子为实数。 -/
theorem asymmetric_realFactors : RealScatteringFactors asymmetricCrystal := by
  intro j
  fin_cases j <;> simp [asymmetricCrystal]

/-- **Friedel's law without an inversion center.**  Although
`asymmetricCrystal` has no inversion symmetry, its intensities at `1` and `-1`
agree.

**无反演中心时的 Friedel 定律。** 尽管 `asymmetricCrystal` 没有反演对称，
其 `1` 与 `-1` 处强度仍相等。 -/
theorem asymmetric_friedel_intensity :
    intensity asymmetricCrystal (-1 : ℝ) = intensity asymmetricCrystal (1 : ℝ) :=
  friedel_intensity asymmetricCrystal asymmetric_realFactors 1

/-! ### Numerical orbit–stabilizer counts -/

/-- The stabilizer of the reflection `1` under inversion is trivial.

反射 `1` 在反演下的稳定子平凡。 -/
theorem c2_stabilizer_one : MulAction.stabilizer C2 (1 : ℝ) = ⊥ := by
  ext k
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro hk
    rcases c2_cases k with h | h
    · exact h
    · rw [h, c2_smul_gen] at hk
      norm_num at hk
  · intro hk
    rw [hk]
    exact c2_smul_one ℝ 1

/-- The stabilizer of the origin under inversion is the whole group.

原点在反演下的稳定子为全群。 -/
theorem c2_stabilizer_zero : MulAction.stabilizer C2 (0 : ℝ) = ⊤ := by
  ext k
  rw [MulAction.mem_stabilizer_iff]
  simp [c2_smul_zero]

/-- The orbit of the reflection `1` has two elements (the free-orbit case).

反射 `1` 的轨道有两个元素（自由轨道情形）。 -/
theorem c2_orbit_one_card : Fintype.card (MulAction.orbit C2 (1 : ℝ)) = 2 := by
  have h := orbit_multiplicity (G := C2) (V := ℝ) (1 : ℝ)
  have hstab : Fintype.card (MulAction.stabilizer C2 (1 : ℝ)) = 1 := by
    rw [← Nat.card_eq_fintype_card, c2_stabilizer_one]
    exact Subgroup.card_bot
  rw [hstab, Fintype.card_multiplicative, ZMod.card] at h
  simpa using h

/-- The orbit of the origin has one element (the fixed-point case).

原点的轨道只有一个元素（不动点情形）。 -/
theorem c2_orbit_zero_card : Fintype.card (MulAction.orbit C2 (0 : ℝ)) = 1 := by
  have h := orbit_multiplicity (G := C2) (V := ℝ) (0 : ℝ)
  have hstab : Fintype.card (MulAction.stabilizer C2 (0 : ℝ)) = 2 := by
    rw [← Nat.card_eq_fintype_card, c2_stabilizer_zero, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hstab, Fintype.card_multiplicative, ZMod.card] at h
  simpa using h

/-- The Laue orbit–stabilizer count on `C₂ × C₂`: the Laue group has order `4`.

`C₂ × C₂` 上的拉埃轨道-稳定子计数：拉埃群的阶为 `4`。 -/
theorem c2_laue_orbit_multiplicity :
    Fintype.card (MulAction.orbit (C2 × C2) (1 : ℝ)) *
        Fintype.card (MulAction.stabilizer (C2 × C2) (1 : ℝ)) = 4 := by
  have h := laue_orbit_multiplicity_two (G := C2) (V := ℝ) (1 : ℝ)
  rw [Fintype.card_multiplicative, ZMod.card] at h
  simpa using h

/-- The Friedel mate `-1` lies in the Laue orbit of `1` on `C₂ × C₂`.

Friedel 伴点 `-1` 位于 `C₂ × C₂` 下 `1` 的拉埃轨道中。 -/
theorem c2_friedel_mem_laue_orbit :
    (-1 : ℝ) ∈ MulAction.orbit (C2 × C2) (1 : ℝ) :=
  friedel_mem_laue_orbit (G := C2) (V := ℝ) 1

end

end LAUE
