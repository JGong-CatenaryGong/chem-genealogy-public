/-
  Relation artifact — TH-000058 (BASIS) × TH-000075 (PESStat).

  Statements module: the main declaration `ChemRelation.Result`, the compatibility-boundary
  and exclusion lemmas, and concrete non-vacuity witnesses.

  关系工件 —— TH-000058（BASIS）× TH-000075（PESStat）。
  陈述模块：主声明 `ChemRelation.Result`、相容性边界与排除点引理，以及非空具体见证。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

/-! ## Primary declaration -/

/--
【中文】**主声明（条件组合）。** 设 `α > 0`（左侧 `BASIS.gto_overlap_integral_closed_form`
的显式假设 `hα`），`M` 为右侧的单模二次势能面模型，且显式桥前提 `hB` 成立
（`M.curvature 0 = 2α`、`M.geometry 0 = A`）。则：
1. （解码）`M` 沿唯一简正模的指数解码恰为左侧 Gaussian 原初 `BASIS.gauss1D α`；
2. （右侧分类）`M` 的 Hessian 正定，故驻点几何是局部极小点（右侧
   `PESStat.positiveDefinite_isLocalMinimum`）；
3. （右侧频率）唯一简正模具有实谐振频率（右侧
   `PESStat.StationaryModel.positiveCurvature_realFrequency`）；
4. （左侧解析可积性）解码函数与自身的重叠积分严格为正，其闭式由左侧主定理
   `BASIS.gto_overlap_integral_closed_form` 给出。

[English] **Main declaration (conditional composition).** Let `α > 0` (the explicit
hypothesis `hα` of the left `BASIS.gto_overlap_integral_closed_form`), let `M` be a one-mode
quadratic potential-energy-surface model of the right endpoint, and let the explicit bridge
premise `hB` hold (`M.curvature 0 = 2α`, `M.geometry 0 = A`). Then:
1. (decoding) the exponential decoding of `M` along its unique normal mode is exactly the
   left Gaussian primitive `BASIS.gauss1D α`;
2. (right-hand classification) the Hessian of `M` is positive definite, so the stationary
   geometry is a local minimum (right-hand `PESStat.positiveDefinite_isLocalMinimum`);
3. (right-hand frequency) the unique normal mode has a real harmonic frequency (right-hand
   `PESStat.StationaryModel.positiveCurvature_realFrequency`);
4. (left-hand analytic integrability) the overlap integral of the decoded function with itself
   is strictly positive, with the closed form given by the left main theorem
   `BASIS.gto_overlap_integral_closed_form`.
-/
theorem Result (α A : ℝ) (hα : 0 < α) (M : PESStat.StationaryModel 1)
    (hB : bridgePremise α A M) :
    (∀ t : ℝ, decode M t = BASIS.gauss1D α t) ∧
      M.IsPositiveDefinite ∧ M.IsLocalMinimum ∧
      PESStat.HasRealHarmonicFrequency (M.curvature 0) ∧
      0 < ∫ x : ℝ, decodeAt M x * decodeAt M x := by
  refine ⟨?_, bridge_positiveDefinite hα hB, bridge_isLocalMinimum hα hB,
    bridge_hasRealHarmonicFrequency hα hB, decodeAt_self_overlap_pos hα hB⟩
  intro t
  rw [decode_eq_gauss1D, hB.1]
  have h : curvatureOfExponent α / 2 = α := by
    unfold curvatureOfExponent
    ring
  rw [h]

/-! ## The bridge covers the whole Gaussian-primitive family of the candidate space -/

/--
【中文】桥的完备性：候选空间内每个左侧 Gaussian 原初 `BASIS.gauss1D α (x - A)` 都是某个
右侧单模模型的解码值（见证 `gaussianModel α A`）。

[English] Completeness of the bridge: every left Gaussian primitive
`BASIS.gauss1D α (x - A)` of the candidate space is the decoded value of some right one-mode
model (witness `gaussianModel α A`).
-/
theorem bridge_covers_gauss1D (α A : ℝ) :
    ∃ M : PESStat.StationaryModel 1, bridgePremise α A M ∧
      ∀ x : ℝ, decodeAt M x = BASIS.gauss1D α (x - A) :=
  ⟨gaussianModel α A, gaussianModel_bridge α A,
    fun x => decodeAt_eq_gauss1D_of_bridge (gaussianModel_bridge α A) x⟩

/-! ## Compatibility boundary: the flat mode (zero exponent) -/

/--
【中文】**相容性边界（`α = 0`）。** 零指数对应右侧的零模：解码函数退化为常数 1（左侧
`BASIS.gauss1D 0` 不再衰减，闭式重叠积分的假设 `hα` 失效），模型既非正定也不具有过渡态
谱（右侧 `PESStat.StationaryModel.not_classified_of_flatOrMulti`）。

[English] **Compatibility boundary (`α = 0`).** The zero exponent corresponds to the
right-hand zero mode: the decoded function degenerates to the constant 1 (the left
`BASIS.gauss1D 0` no longer decays, so the hypothesis `hα` of the closed-form overlap integral
fails), and the model is neither positive definite nor has the transition-state spectrum
(right-hand `PESStat.StationaryModel.not_classified_of_flatOrMulti`).
-/
theorem flat_boundary {A : ℝ} {M : PESStat.StationaryModel 1} (hB : bridgePremise 0 A M) :
    (∀ t : ℝ, decode M t = 1) ∧ ¬ M.IsPositiveDefinite ∧
      ¬ (M.IsPositiveDefinite ∨ M.HasTransitionStateSpectrum) := by
  have hcur : M.curvature 0 = 0 := by
    rw [hB.1]
    unfold curvatureOfExponent
    ring
  have hnotpd : ¬ M.IsPositiveDefinite := by
    intro hpd
    have h0 := hpd 0
    linarith
  have hcount : M.negativeModeCount = 0 := by
    unfold PESStat.StationaryModel.negativeModeCount
    have hemp : (Finset.univ.filter (fun i : Fin 1 => M.curvature i < 0)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      rw [fin1_eq_zero i, hcur]
      linarith
    rw [hemp]
    simp
  refine ⟨?_, hnotpd, ?_⟩
  · intro t
    rw [decode_eq_gauss1D, hcur]
    unfold BASIS.gauss1D
    simp
  · exact PESStat.StationaryModel.not_classified_of_flatOrMulti M (Or.inl ⟨hcount, hnotpd⟩)

/-! ## Compatibility boundary: the negative exponent is the imaginary-frequency regime -/

/--
【中文】**相容性边界（`α < 0`）。** 负指数对应右侧的负曲率：唯一简正模是虚频率且没有实
谐振频率（右侧 `PESStat.negativeCurvature_imaginaryFrequency`），驻点几何
不是局部极小点（右侧 `not_isLocalMinimum_of_negativeMode`），而解码函数在偏离中心处严格
大于 1（不再衰减）。因此左侧的 `α > 0` 假设恰好是右侧极小点类的边界。

[English] **Compatibility boundary (`α < 0`).** A negative exponent corresponds to a
right-hand negative curvature: the unique normal mode is an imaginary frequency with no real
harmonic frequency (right-hand
`PESStat.negativeCurvature_imaginaryFrequency`), the stationary geometry is not
a local minimum (right-hand `not_isLocalMinimum_of_negativeMode`), and the decoded function is
strictly larger than 1 away from the centre (it no longer decays). Hence the left-hand
hypothesis `α > 0` is exactly the boundary of the right-hand minimum class.
-/
theorem unstable_boundary {α A : ℝ} (hα : α < 0) {M : PESStat.StationaryModel 1}
    (hB : bridgePremise α A M) :
    PESStat.IsImaginaryFrequency (M.curvature 0) ∧
      ¬ PESStat.HasRealHarmonicFrequency (M.curvature 0) ∧ ¬ M.IsLocalMinimum ∧
      (∀ t : ℝ, t ≠ 0 → 1 < decode M t) := by
  have hcur : M.curvature 0 < 0 := by
    rw [hB.1]
    unfold curvatureOfExponent
    linarith
  have him := PESStat.negativeCurvature_imaginaryFrequency M 0 hcur
  refine ⟨him.1, him.2, PESStat.StationaryModel.not_isLocalMinimum_of_negativeMode M ⟨0, hcur⟩,
    ?_⟩
  intro t ht
  rw [decode_eq_gauss1D, hB.1]
  unfold BASIS.gauss1D curvatureOfExponent
  rw [Real.one_lt_exp_iff]
  have h1 : -(2 * α / 2) = -α := by ring
  rw [h1]
  exact mul_pos (by linarith) (sq_pos_of_ne_zero ht)

/-! ## Exclusion point: a 1s Slater orbital is never a decoded quadratic model -/

/--
【中文】**排除点（可区分性）。** 对任意 `ζ > 0` 与任意单模二次模型 `M`，`M` 的解码函数
都不等于左侧的 1s Slater 径向因子 `BASIS.stoRadial 1 ζ`。理由：解码函数在其中心处的导数
为 0（`ChemRelation.decode_deriv_zero`），而 1s Slater 径向因子在核处的导数为 `-ζ ≠ 0`
（左侧 `BASIS.deriv_stoRadial_one_zero`）。这是左侧尖点定理在右侧二次模型类上的直接
后果：指数解码的像只含 Gaussian 原初，不含 Slater 轨道。

[English] **Exclusion point (distinguishability).** For every `ζ > 0` and every one-mode
quadratic model `M`, the decoded function of `M` is not the left 1s Slater radial factor
`BASIS.stoRadial 1 ζ`. Indeed the decoded function has derivative 0 at its centre
(`ChemRelation.decode_deriv_zero`), while the 1s Slater radial factor has derivative `-ζ ≠ 0`
at the nucleus (left-hand `BASIS.deriv_stoRadial_one_zero`). This is the direct consequence of
the left-hand cusp theorem on the right-hand quadratic model class: the image of the
exponential decoding contains Gaussian primitives only, never Slater orbitals.
-/
theorem sto_not_decodable {ζ : ℝ} (hζ : 0 < ζ) (M : PESStat.StationaryModel 1)
    (h : ∀ t : ℝ, decode M t = BASIS.stoRadial 1 ζ t) : False := by
  have heq : decode M = BASIS.stoRadial 1 ζ := funext h
  have hd := decode_deriv_zero M
  rw [heq, BASIS.deriv_stoRadial_one_zero ζ] at hd
  linarith

/-! ## Concrete non-vacuity witnesses -/

/--
【中文】非空具体见证（`α = 1`、`A = 0`）：桥前提可满足，且主声明的四个结论全部成立。

[English] Concrete non-vacuity witness (`α = 1`, `A = 0`): the bridge premise is satisfiable
and all four conclusions of the main declaration hold.
-/
theorem witness_gaussianModel :
    bridgePremise 1 0 (gaussianModel 1 0) ∧
      (gaussianModel 1 0).IsPositiveDefinite ∧
      (gaussianModel 1 0).IsLocalMinimum ∧
      PESStat.HasRealHarmonicFrequency ((gaussianModel 1 0).curvature 0) ∧
      (∀ x : ℝ, decodeAt (gaussianModel 1 0) x = BASIS.gauss1D 1 x) ∧
      0 < ∫ x : ℝ, decodeAt (gaussianModel 1 0) x * decodeAt (gaussianModel 1 0) x := by
  have hB : bridgePremise 1 0 (gaussianModel 1 0) := gaussianModel_bridge 1 0
  have h := Result 1 0 (by norm_num) (gaussianModel 1 0) hB
  exact ⟨hB, h.2.1, h.2.2.1, h.2.2.2.1,
    fun x => by rw [decodeAt_eq_gauss1D_of_bridge hB, sub_zero], h.2.2.2.2⟩

/--
【中文】零指数边界的具体见证：`gaussianModel 0 0` 既非正定也不具有过渡态谱，且其解码
函数是常数 1。

[English] Concrete witness of the zero-exponent boundary: `gaussianModel 0 0` is neither
positive definite nor has the transition-state spectrum, and its decoded function is the
constant 1.
-/
theorem witness_flat_boundary :
    (∀ t : ℝ, decode (gaussianModel 0 0) t = 1) ∧
      ¬ ((gaussianModel 0 0).IsPositiveDefinite ∨ (gaussianModel 0 0).HasTransitionStateSpectrum) := by
  have h := flat_boundary (gaussianModel_bridge 0 0)
  exact ⟨h.1, h.2.2⟩

/--
【中文】负指数边界的具体见证：`gaussianModel (-1) 0` 的唯一简正模是虚频率，驻点几何不是
局部极小点。

[English] Concrete witness of the negative-exponent boundary: the unique normal mode of
`gaussianModel (-1) 0` is an imaginary frequency and the stationary geometry is not a local
minimum.
-/
theorem witness_unstable_boundary :
    PESStat.IsImaginaryFrequency ((gaussianModel (-1) 0).curvature 0) ∧
      ¬ PESStat.HasRealHarmonicFrequency ((gaussianModel (-1) 0).curvature 0) ∧
      ¬ (gaussianModel (-1) 0).IsLocalMinimum := by
  have h := unstable_boundary (α := -1) (A := 0) (by norm_num) (gaussianModel_bridge (-1) 0)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/--
【中文】排除点的具体见证（`ζ = 1`）：没有任何单模二次模型解码为 1s Slater 径向因子。

[English] Concrete witness of the exclusion point (`ζ = 1`): no one-mode quadratic model
decodes to the 1s Slater radial factor.
-/
theorem witness_sto_excluded :
    ∀ M : PESStat.StationaryModel 1, ¬ (∀ t : ℝ, decode M t = BASIS.stoRadial 1 1 t) :=
  fun M h => sto_not_decodable (by norm_num) M h

end ChemRelation
