/-
  Theory TH-000146 — Laue Symmetry and Reflection-Orbit Counting
  Proof module A: structure-factor and intensity invariance.

  理论卡 TH-000146 —— 拉埃对称性与反射轨道计数
  证明模块 A：结构因子与强度的不变性。

  Formalized assertions of the card:

  * `structureFactor_smul_of_permutes`: if a point operation `g` permutes the
    atoms and preserves the scattering factors, then
    `F(g • G) = F(G)` for every reciprocal vector `G` (the card's
    `F(Q𝐆) = F(𝐆)`).
  * `intensity_smul_of_permutes` and `intensity_invariant`: hence
    `I(g • G) = I(G)` (the card's `I(Q𝐆) = I(𝐆)`).
  * `intensity_const_on_orbit`: all reflections in one point-group orbit have
    the same intensity.
  * `friedel_structureFactor` and `friedel_intensity`: for real atomic
    scattering factors, `F(-G) = conj F(G)` and therefore `I(-G) = I(G)`
    (Friedel's law), even when the space group contains no inversion.
  * `friedel_intensity_fails_for_complex_factors`: with non-real (anomalous)
    scattering factors the intensity need not be inversion symmetric, so the
    real-factor hypothesis is essential.

  与理论卡的对应：

  * `structureFactor_smul_of_permutes`：点操作 `g` 置换原子且保持散射因子时，
    对任意倒易矢量 `G` 有 `F(g • G) = F(G)`（卡片 `F(Q𝐆) = F(𝐆)`）。
  * `intensity_smul_of_permutes`、`intensity_invariant`：故 `I(g • G) = I(G)`
    （卡片 `I(Q𝐆) = I(𝐆)`）。
  * `intensity_const_on_orbit`：同一轨道上的反射强度相同。
  * `friedel_structureFactor`、`friedel_intensity`：实原子散射因子下
    `F(-G) = conj F(G)`，故 `I(-G) = I(G)`（Friedel 定律），即使空间群不含
    反演。
  * `friedel_intensity_fails_for_complex_factors`：非实（反常）散射因子下强度
    不必反演对称，故实因子假设不可省。
-/
import Definitions

namespace LAUE

open scoped BigOperators InnerProductSpace

noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Invariance of the structure factor under atom permutations -/

/-- **Structure-factor invariance.**  If a point operation `g` permutes the
atoms (`pos (σ j) = g • pos j`) and preserves the scattering factors
(`f (σ j) = f j`), then `F(g • G) = F(G)`.  The proof reindexes the finite sum
by `σ` and uses that `g` is an isometry of the reciprocal space.

**结构因子不变性。** 若点操作 `g` 置换原子（`pos (σ j) = g • pos j`）并保持
散射因子（`f (σ j) = f j`），则 `F(g • G) = F(G)`。证明用 `σ` 对有限和重
指标，并利用 `g` 是倒易空间的等距变换。 -/
theorem structureFactor_smul_of_permutes {G : Type*} [Group G] [MulAction G V]
    [IsPointGroupAction G V] (C : Crystal n V) (g : G) (v : V)
    (h : PermutesAtoms C g) :
    structureFactor C (g • v) = structureFactor C v := by
  obtain ⟨σ, hpos, hf⟩ := h
  calc structureFactor C (g • v)
      = ∑ j : Fin n,
          C.f (σ j) * Complex.exp (Complex.I *
            Complex.ofReal (⟪g • v, C.pos (σ j)⟫_ℝ)) := by
        rw [structureFactor]
        exact (Equiv.sum_comp σ
          (fun j : Fin n => C.f j * Complex.exp (Complex.I *
            Complex.ofReal (⟪g • v, C.pos j⟫_ℝ)))).symm
    _ = ∑ j : Fin n,
          C.f j * Complex.exp (Complex.I * Complex.ofReal (⟪v, C.pos j⟫_ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hf j, hpos j, pointGroup_inner g v (C.pos j)]
    _ = structureFactor C v := rfl

/-- **Intensity invariance.**  Under the same hypotheses,
`I(g • G) = I(G)`.

**强度不变性。** 在相同假设下 `I(g • G) = I(G)`。 -/
theorem intensity_smul_of_permutes {G : Type*} [Group G] [MulAction G V]
    [IsPointGroupAction G V] (C : Crystal n V) (g : G) (v : V)
    (h : PermutesAtoms C g) :
    intensity C (g • v) = intensity C v := by
  rw [intensity, intensity, structureFactor_smul_of_permutes C g v h]

/-- **Point-group intensity invariance.**  If every element of the point group
permutes the atoms, then every point operation preserves the intensity.

**点群强度不变性。** 若点群每个元素都置换原子，则每个点操作保持强度。 -/
theorem intensity_invariant {G : Type*} [Group G] [MulAction G V]
    [IsPointGroupAction G V] (C : Crystal n V) (h : AtomPermuting (G := G) C)
    (g : G) (v : V) : intensity C (g • v) = intensity C v :=
  intensity_smul_of_permutes C g v (h g)

/-- **Constant intensity on a reflection orbit.**  All geometrically equivalent
reflections in the orbit of `G` carry the same intensity.

**反射轨道上的常强度。** 轨道中所有几何等价反射具有相同强度。 -/
theorem intensity_const_on_orbit {G : Type*} [Group G] [MulAction G V]
    [IsPointGroupAction G V] (C : Crystal n V) (h : AtomPermuting (G := G) C)
    {v w : V} (hw : w ∈ reflectionOrbit (G := G) v) :
    intensity C w = intensity C v := by
  obtain ⟨g, hg⟩ := hw
  rw [← hg]
  exact intensity_invariant C h g v

/-- The intensity is an invariant observable in the sense of the shared kernel
interface `ChemLean.Kernel.IsInvariantObservable`: every point operation
preserves it.

强度是共享 kernel 接口 `ChemLean.Kernel.IsInvariantObservable` 意义下的不变
可观测量：每个点操作都保持它。 -/
theorem intensity_isInvariantObservable {G : Type*} [Group G] [MulAction G V]
    [IsPointGroupAction G V] (C : Crystal n V) (h : AtomPermuting (G := G) C) :
    ChemLean.Kernel.IsInvariantObservable (G := G) (X := V)
      (fun v => intensity C v) :=
  fun g v => intensity_invariant C h g v

/-! ### Friedel's law -/

/-- The exponential of the conjugate phase is the conjugate of the exponential:
for real `r`, `exp(i·(-r)) = conj(exp(i·r))`.

共轭相位的指数等于指数的共轭：对实数 `r`，`exp(i·(-r)) = conj(exp(i·r))`。 -/
lemma exp_neg_phase (r : ℝ) :
    Complex.exp (Complex.I * Complex.ofReal (-r)) =
      starRingEnd ℂ (Complex.exp (Complex.I * Complex.ofReal r)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- **Friedel's law for the structure factor.**  With real atomic scattering
factors, `F(-G) = conj F(G)`.

**结构因子的 Friedel 定律。** 实原子散射因子下 `F(-G) = conj F(G)`。 -/
theorem friedel_structureFactor (C : Crystal n V) (hreal : RealScatteringFactors C)
    (v : V) : structureFactor C (-v) = starRingEnd ℂ (structureFactor C v) := by
  rw [structureFactor, structureFactor, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_mul]
  have hconj : starRingEnd ℂ (C.f j) = C.f j := by
    exact Complex.conj_eq_iff_im.mpr (hreal j)
  rw [hconj]
  rw [inner_neg_left]
  rw [exp_neg_phase (⟪v, C.pos j⟫_ℝ)]

/-- **Friedel's law for intensities.**  With real atomic scattering factors,
`I(-G) = I(G)`, even when inversion is not a symmetry of the space group.

**强度的 Friedel 定律。** 实原子散射因子下 `I(-G) = I(G)`，即使空间群不含
反演对称。 -/
theorem friedel_intensity (C : Crystal n V) (hreal : RealScatteringFactors C)
    (v : V) : intensity C (-v) = intensity C v := by
  rw [intensity, intensity, friedel_structureFactor C hreal v]
  simp

/-! ### A separating example: complex (anomalous) scattering factors -/

/-- The crystal with two atoms used to show that the real-factor hypothesis is
essential: one atom at the origin with factor `1`, one atom at `π/2` with
factor `i`.

用于说明实因子假设不可省的两原子晶体：原点处因子为 `1`，`π/2` 处因子
为 `i`。 -/
def complexFactorCrystal : Crystal 2 ℝ where
  pos j := if j = 0 then 0 else Real.pi / 2
  f j := if j = 0 then 1 else Complex.I

/-- `exp(i·π/2) = i`（实数相位的写法）。 -/
lemma exp_I_pi_div_two_ofReal :
    Complex.exp (Complex.I * Complex.ofReal (Real.pi / 2)) = Complex.I := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `exp(i·π/2) = i`.  `exp(i·π/2) = i`。 -/
lemma exp_I_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
  rw [show (Real.pi : ℂ) / 2 = Complex.ofReal (Real.pi / 2) by push_cast; ring]
  exact exp_I_pi_div_two_ofReal

/-- `exp(-i·π/2) = -i`.  `exp(-i·π/2) = -i`。 -/
lemma exp_neg_I_pi_div_two_ofReal :
    Complex.exp (Complex.I * Complex.ofReal (-(Real.pi / 2))) = -Complex.I := by
  rw [exp_neg_phase (Real.pi / 2), exp_I_pi_div_two_ofReal]
  simp

/-- `exp(-i·π/2) = -i`（另一种写法）。 -/
lemma exp_neg_I_pi_div_two :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2))) = -Complex.I := by
  rw [show -(Complex.I * ((Real.pi : ℂ) / 2)) =
    -(Complex.I * Complex.ofReal (Real.pi / 2)) by push_cast; ring]
  rw [Complex.exp_neg, exp_I_pi_div_two_ofReal]
  simp

/-- At `G = 1` the two complex atomic contributions cancel: `F(1) = 0`.

`G = 1` 时两个复原子贡献相消：`F(1) = 0`。 -/
lemma structureFactor_complexFactor_at_one :
    structureFactor complexFactorCrystal (1 : ℝ) = 0 := by
  rw [structureFactor, Fin.sum_univ_two]
  simp [complexFactorCrystal, exp_I_pi_div_two]

/-- At `G = -1` the two complex atomic contributions add: `F(-1) = 2`.

`G = -1` 时两个复原子贡献相加：`F(-1) = 2`。 -/
lemma structureFactor_complexFactor_at_neg_one :
    structureFactor complexFactorCrystal (-1 : ℝ) = 2 := by
  rw [structureFactor, Fin.sum_univ_two]
  simp [complexFactorCrystal, exp_neg_I_pi_div_two]
  norm_num

/-- **The real-factor hypothesis is essential.**  For the anomalous
(non-real) two-atom crystal above, the intensities at `G = 1` and `G = -1`
differ (`0` versus `4`), so Friedel's law for intensities fails without real
scattering factors.

**实因子假设不可省。** 对上文的非实（反常）两原子晶体，`G = 1` 与 `G = -1`
处的强度不同（`0` 与 `4`），故没有实散射因子时强度的 Friedel 定律失效。 -/
theorem friedel_intensity_fails_for_complex_factors :
    intensity complexFactorCrystal (1 : ℝ) ≠ intensity complexFactorCrystal (-1 : ℝ) := by
  rw [intensity, intensity, structureFactor_complexFactor_at_one,
    structureFactor_complexFactor_at_neg_one]
  norm_num

end

end LAUE
