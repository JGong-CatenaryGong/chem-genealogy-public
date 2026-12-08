/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Proofs/SphereMeasure.lean — 均匀球面测度及其二阶矩 / the uniform sphere measure and its second moments

  【中文】本模块建立各向同性平均所需的测度论事实。Mathlib 的 `Measure.toSphere` 给出球面上的
  旋转不变测度，但库中没有它的任何积分公式，所以这里从零证明：
  * `uniformSphere` 是概率测度（`uniformSphere_univ`）；
  * 不变性：对 `Dir` 的任意线性等距 `T`，`uniformSphere` 在其球面限制下不变
    （`uniformSphere_map`、`integral_uniformSphere_comp`）；
  * 可积性：紧球面上的连续函数可积（`continuous_integrable`）；
  * 两个具体对称：沿坐标轴的反射 `lineReflect i` 与坐标置换 `coordPerm e`；
  * 坐标二阶矩：`coord_moment`，$\int u_i u_j\,d\sigma=\delta_{ij}/3$，由下式得到
    $\sum_i\int u_i^2\,d\sigma=\int\Vert u\Vert^2\,d\sigma=1$；
  * 一般二阶矩：`second_moment`，$\int\langle u,a\rangle^2\,d\sigma=\Vert a\Vert^2/3$。

  [English] This module develops the measure-theoretic facts needed for the isotropic average.
  Mathlib's `Measure.toSphere` provides the rotation-invariant measure on the sphere, but the
  library contains no integration formula for it, so everything is proved from scratch:
  * `uniformSphere` is a probability measure (`uniformSphere_univ`);
  * invariance: `uniformSphere` is invariant under the restriction to the sphere of any linear
    isometry `T` of `Dir` (`uniformSphere_map`, `integral_uniformSphere_comp`);
  * integrability: continuous functions on the compact sphere are integrable
    (`continuous_integrable`);
  * two concrete symmetries: the reflection `lineReflect i` in a coordinate axis and the
    coordinate permutation `coordPerm e`;
  * coordinate second moments: `coord_moment`, $\int u_i u_j\,d\sigma=\delta_{ij}/3$, obtained
    from $\sum_i\int u_i^2\,d\sigma=\int\Vert u\Vert^2\,d\sigma=1$;
  * the general second moment: `second_moment`,
    $\int\langle u,a\rangle^2\,d\sigma=\Vert a\Vert^2/3$.
-/
import Definitions

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Kappa2

/-! ### 基本性质 / Basic properties -/

section Basic

theorem surfaceMeasure_univ : surfaceMeasure univ = (3 : ℕ) * volume (ball (0 : Dir) 1) := by
  simp [surfaceMeasure]

theorem surfaceMeasure_univ_ne_zero : surfaceMeasure univ ≠ 0 := by
  rw [surfaceMeasure_univ]
  exact mul_ne_zero (by norm_num) (measure_ball_pos volume 0 one_pos).ne'

theorem surfaceMeasure_lt_top : surfaceMeasure univ ≠ ⊤ := by
  rw [surfaceMeasure]
  exact measure_ne_top _ _

/-- 【中文】`uniformSphere` 是概率测度。

[English] `uniformSphere` is a probability measure. -/
theorem uniformSphere_univ : uniformSphere univ = 1 := by
  simp only [uniformSphere, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel surfaceMeasure_univ_ne_zero surfaceMeasure_lt_top]

instance : IsProbabilityMeasure uniformSphere where
  measure_univ := uniformSphere_univ

set_option linter.unnecessarySimpa false in
/-- 【中文】单位球面上的点的范数为 1。

[English] Points of the unit sphere have norm 1. -/
theorem norm_coe_sphere (u : Sphere) : ‖(u : Dir)‖ = 1 := by
  have h : dist (u : Dir) (0 : Dir) = 1 := Metric.mem_sphere.mp u.2
  simpa using h

/-- 【中文】`Dir` 中范数为 1 的矢量给出球面上的点。

[English] A vector of `Dir` of norm 1 gives a point of the sphere. -/
def mkSphere (x : Dir) (hx : ‖x‖ = 1) : Sphere :=
  ⟨x, Metric.mem_sphere.mpr (by simpa using hx)⟩

@[simp] theorem coe_mkSphere (x : Dir) (hx : ‖x‖ = 1) : ((mkSphere x hx : Sphere) : Dir) = x := rfl

end Basic

/-! ### 线性等距下的不变性 / Invariance under linear isometries -/

section Invariance

/-- 【中文】线性等距 `T` 在单位球面上的限制（作为同胚）。

[English] The restriction of a linear isometry `T` to the unit sphere, as a homeomorphism. -/
noncomputable def restrictIso (T : Dir ≃ₗᵢ[ℝ] Dir) : Sphere ≃ₜ Sphere :=
  T.toHomeomorph.subtype fun x => by simp [T.norm_map]

@[simp] theorem coe_restrictIso (T : Dir ≃ₗᵢ[ℝ] Dir) (u : Sphere) :
    ((restrictIso T u : Sphere) : Dir) = T (u : Dir) := rfl

theorem volume_image (T : Dir ≃ₗᵢ[ℝ] Dir) (A : Set Dir) : volume (T '' A) = volume A := by
  have hmp : Measure.map (T : Dir → Dir) volume = volume := T.measurePreserving.map_eq
  have hc : (T : Dir → Dir) = (T.toMeasurableEquiv : Dir → Dir) := by simp
  calc volume (T '' A)
      = (Measure.map (T : Dir → Dir) volume) (T '' A) := by rw [hmp]
    _ = volume (T ⁻¹' (T '' A)) := by rw [hc]; exact MeasurableEquiv.map_apply _ _
    _ = volume A := by rw [preimage_image_eq A T.injective]

set_option linter.unnecessarySimpa false in
/-- 【中文】未归一化球面测度在线性等距下不变。证明直接用锥公式
`toSphere_apply'`：$\sigma(s)=3\,\mathrm{vol}(Ioo(0,1)\cdot s)$，而线性等距保持 Lebesgue 测度
与锥结构。

[English] The unnormalized sphere measure is invariant under linear isometries. The proof uses
the cone formula `toSphere_apply'`: $\sigma(s)=3\,\mathrm{vol}(Ioo(0,1)\cdot s)$, while a linear
isometry preserves Lebesgue measure and the cone structure. -/
theorem surfaceMeasure_map (T : Dir ≃ₗᵢ[ℝ] Dir) :
    Measure.map (restrictIso T) surfaceMeasure = surfaceMeasure := by
  ext1 s hs
  rw [Measure.map_apply (restrictIso T).measurable hs, surfaceMeasure, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((restrictIso T).measurable hs)]
  have h1 : (Subtype.val '' (restrictIso T ⁻¹' s)) = T ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨restrictIso T u, hu, rfl⟩
    · rintro ⟨v, hv, hx⟩
      have hn : ‖x‖ = 1 := by
        have h3 : ‖(v : Dir)‖ = 1 := norm_coe_sphere v
        rw [hx, T.norm_map] at h3
        exact h3
      have hmem : x ∈ sphere (0 : Dir) 1 := Metric.mem_sphere.mpr (by simpa using hn)
      have h2 : (restrictIso T ⟨x, hmem⟩ : Sphere) = v :=
        Subtype.ext (by rw [coe_restrictIso]; exact hx.symm)
      exact ⟨⟨x, hmem⟩, by rw [mem_preimage, h2]; exact hv, rfl⟩
  have h2 : T '' (Ioo (0 : ℝ) 1 • (T ⁻¹' (Subtype.val '' s))) = Ioo (0 : ℝ) 1 • (Subtype.val '' s) := by
    ext y
    simp only [mem_image, mem_smul, mem_preimage]
    constructor
    · rintro ⟨x, ⟨r, hr, z, ⟨v, hv, hvz⟩, rfl⟩, hTx⟩
      exact ⟨r, hr, (v : Dir), ⟨v, hv, rfl⟩, by rw [hvz, ← T.map_smul]; exact hTx⟩
    · rintro ⟨r, hr, w, ⟨v, hv, hvw⟩, rfl⟩
      refine ⟨r • T.symm w, ⟨r, hr, T.symm w, ⟨v, hv, ?_⟩, rfl⟩, ?_⟩
      · rw [T.apply_symm_apply, hvw]
      · rw [T.map_smul, T.apply_symm_apply]
  rw [h1, ← h2, volume_image]

/-- 【中文】均匀球面概率测度在线性等距下不变。

[English] The uniform sphere probability measure is invariant under linear isometries. -/
theorem uniformSphere_map (T : Dir ≃ₗᵢ[ℝ] Dir) :
    Measure.map (restrictIso T) uniformSphere = uniformSphere := by
  rw [uniformSphere,
    Measure.map_smul _ (restrictIso T).measurableEmbedding.measurable.aemeasurable,
    surfaceMeasure_map]

/-- 【中文】换元公式：对可积的 `f`，$\int f\,d\sigma=\int f\circ T\,d\sigma$。

[English] Change of variables: for integrable `f`, $\int f\,d\sigma=\int f\circ T\,d\sigma$. -/
theorem integral_uniformSphere_comp (T : Dir ≃ₗᵢ[ℝ] Dir) {f : Sphere → ℝ}
    (hf : Integrable f uniformSphere) :
    ∫ u, f (restrictIso T u) ∂uniformSphere = ∫ u, f u ∂uniformSphere := by
  have h := uniformSphere_map T
  have hm : AEStronglyMeasurable f (Measure.map (restrictIso T) uniformSphere) := by
    rw [h]; exact hf.aestronglyMeasurable
  have h1 := integral_map ((restrictIso T).measurableEmbedding.measurable.aemeasurable) hm
  rw [h] at h1
  exact h1.symm

end Invariance

/-! ### 可积性 / Integrability -/

section Integrability

/-- 【中文】紧空间上的连续函数关于有限测度可积。

[English] A continuous function on a compact space is integrable with respect to a finite
measure. -/
theorem continuous_integrable_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  have hc : IsCompact (range f) := isCompact_range hf
  obtain ⟨C, hC⟩ := hc.bddAbove
  obtain ⟨D, hD⟩ := hc.bddBelow
  refine Integrable.of_mem_Icc D C hf.aemeasurable (Filter.Eventually.of_forall fun u => ?_)
  exact ⟨hD (mem_range_self u), hC (mem_range_self u)⟩

/-- 【中文】坐标函数 $u\mapsto u_i$ 在球面上连续。

[English] The coordinate function $u\mapsto u_i$ is continuous on the sphere. -/
theorem continuous_coord (i : Fin 3) : Continuous (fun u : Sphere => (u : Dir) i) :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-- 【中文】球面上连续函数的积分有定义：实数值连续函数关于 `uniformSphere` 可积。

[English] Integrals of continuous functions on the sphere are defined: a real-valued continuous
function is integrable with respect to `uniformSphere`. -/
theorem continuous_integrable {f : Sphere → ℝ} (hf : Continuous f) :
    Integrable f uniformSphere :=
  continuous_integrable_compact hf

end Integrability

/-! ### 两个对称 / Two symmetries -/

section Symmetries

/-- 【中文】关于坐标轴直线 $\mathbb{R}e_i$ 的反射（`Submodule.reflection`）：保持第 `i` 个坐标，
将其余两个坐标变号。

[English] The reflection in the coordinate line $\mathbb{R}e_i$ (`Submodule.reflection`): it keeps
the `i`-th coordinate and negates the other two. -/
noncomputable def lineReflect (i : Fin 3) : Dir ≃ₗᵢ[ℝ] Dir :=
  (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).reflection

theorem lineReflect_apply (i : Fin 3) (x : Dir) :
    lineReflect i x = (2 * x i : ℝ) • EuclideanSpace.single i (1 : ℝ) - x := by
  rw [lineReflect, Submodule.reflection_singleton_apply]
  have h1 : ⟪(EuclideanSpace.single i (1 : ℝ) : Dir), x⟫ = x i := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : Dir)‖ = 1 := by simp
  rw [h1, h2]
  module

/-- 【中文】反射的坐标公式：$(T_i x)_k=x_k$（$k=i$），$(T_i x)_k=-x_k$（$k\ne i$）。

[English] Coordinate formula of the reflection: $(T_i x)_k=x_k$ for $k=i$ and $(T_i x)_k=-x_k$ for
$k\ne i$. -/
theorem lineReflect_coord (i k : Fin 3) (x : Dir) :
    (lineReflect i x) k = if k = i then x k else - x k := by
  rw [lineReflect_apply i]
  by_cases h : k = i
  · simp [h, two_mul]
  · simp [h]

/-- 【中文】坐标置换 `e` 诱导的线性等距。

[English] The linear isometry induced by the coordinate permutation `e`. -/
noncomputable def coordPerm (e : Fin 3 ≃ Fin 3) : Dir ≃ₗᵢ[ℝ] Dir :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

/-- 【中文】置换的坐标公式：$(P_e x)_k=x_{e^{-1}(k)}$。

[English] Coordinate formula of the permutation: $(P_e x)_k=x_{e^{-1}(k)}$. -/
theorem coordPerm_apply (e : Fin 3 ≃ Fin 3) (x : Dir) (k : Fin 3) :
    (coordPerm e x) k = x (e.symm k) := by
  rw [coordPerm, LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

end Symmetries

/-! ### 二阶矩 / Second moments -/

section Moments

/-- 【中文】非对角坐标二阶矩为零：$i\ne k$ 时 $\int u_i u_k\,d\sigma=0$。证明：沿坐标轴 $i$
的反射 $T_i$ 保持测度，且把 $u_i u_k$ 变为 $-u_i u_k$，故积分等于自身的相反数。

[English] The off-diagonal coordinate second moment vanishes: $\int u_i u_k\,d\sigma=0$ for
$i\ne k$. Proof: the reflection $T_i$ in coordinate axis $i$ preserves the measure and sends
$u_i u_k$ to $-u_i u_k$, so the integral equals its own negative. -/
theorem coord_moment_offdiag {i k : Fin 3} (hik : i ≠ k) :
    (∫ u : Sphere, ((u : Dir) i) * ((u : Dir) k) ∂uniformSphere) = 0 := by
  have hf : Continuous (fun u : Sphere => ((u : Dir) i) * ((u : Dir) k)) :=
    (continuous_coord i).mul (continuous_coord k)
  have h := integral_uniformSphere_comp (lineReflect i) (continuous_integrable hf)
  have hcomp : ∀ u : Sphere,
      ((restrictIso (lineReflect i) u : Dir) i) * ((restrictIso (lineReflect i) u : Dir) k)
        = -(((u : Dir) i) * ((u : Dir) k)) := by
    intro u
    rw [coe_restrictIso, lineReflect_coord, lineReflect_coord]
    simp [Ne.symm hik]
  rw [integral_congr_ae (Filter.Eventually.of_forall hcomp)] at h
  rw [integral_neg] at h
  linarith

/-- 【中文】对角坐标二阶矩与坐标无关：$\int u_i^2\,d\sigma=\int u_k^2\,d\sigma$。证明：交换
坐标 $i$、$k$ 的置换保持测度。

[English] The diagonal coordinate second moment does not depend on the coordinate:
$\int u_i^2\,d\sigma=\int u_k^2\,d\sigma$. Proof: the permutation swapping coordinates $i$ and $k$
preserves the measure. -/
theorem coord_moment_diag_indep (i k : Fin 3) :
    (∫ u : Sphere, ((u : Dir) i) ^ 2 ∂uniformSphere)
      = ∫ u : Sphere, ((u : Dir) k) ^ 2 ∂uniformSphere := by
  by_cases hik : i = k
  · subst hik
    rfl
  · have hf : Continuous (fun u : Sphere => ((u : Dir) k) ^ 2) := (continuous_coord k).pow 2
    have h := integral_uniformSphere_comp (coordPerm (Equiv.swap i k)) (continuous_integrable hf)
    have hcomp : ∀ u : Sphere,
        ((restrictIso (coordPerm (Equiv.swap i k)) u : Dir) k) ^ 2 = ((u : Dir) i) ^ 2 := by
      intro u
      rw [coe_restrictIso, coordPerm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    rw [integral_congr_ae (Filter.Eventually.of_forall hcomp)] at h
    exact h

/-- 【中文】单位球面上坐标平方之和为 1：$\sum_i u_i^2=\Vert u\Vert^2=1$。

[English] On the unit sphere the sum of the squared coordinates is 1:
$\sum_i u_i^2=\Vert u\Vert^2=1$. -/
theorem coord_sq_sum (u : Sphere) : ∑ i, ((u : Dir) i) ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, norm_coe_sphere u]
  norm_num

/-- 【中文】对角坐标二阶矩为 $1/3$：$\int u_i^2\,d\sigma=1/3$。证明：三个对角矩相等，
而它们之和为 $\int\sum_i u_i^2\,d\sigma=\int 1\,d\sigma=1$。

[English] The diagonal coordinate second moment is $1/3$: $\int u_i^2\,d\sigma=1/3$. Proof: the
three diagonal moments are equal, and their sum is $\int\sum_i u_i^2\,d\sigma=\int 1\,d\sigma=1$. -/
theorem coord_moment_diag (i : Fin 3) :
    (∫ u : Sphere, ((u : Dir) i) ^ 2 ∂uniformSphere) = 1 / 3 := by
  have hsum : ∑ j, (∫ u : Sphere, ((u : Dir) j) ^ 2 ∂uniformSphere) = 1 := by
    calc ∑ j, (∫ u : Sphere, ((u : Dir) j) ^ 2 ∂uniformSphere)
        = ∫ u : Sphere, ∑ j, ((u : Dir) j) ^ 2 ∂uniformSphere :=
          (integral_finsetSum Finset.univ (f := fun j (u : Sphere) => ((u : Dir) j) ^ 2)
            (fun j _ => continuous_integrable ((continuous_coord j).pow 2))).symm
      _ = ∫ u : Sphere, (1 : ℝ) ∂uniformSphere :=
          integral_congr_ae (Filter.Eventually.of_forall fun u => coord_sq_sum u)
      _ = 1 := by simp
  have hindep : ∀ j : Fin 3, (∫ u : Sphere, ((u : Dir) j) ^ 2 ∂uniformSphere)
      = ∫ u : Sphere, ((u : Dir) i) ^ 2 ∂uniformSphere :=
    fun j => (coord_moment_diag_indep i j).symm
  simp only [hindep, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  norm_num at hsum
  linarith

/-- 【中文】坐标二阶矩：$\int u_i u_k\,d\sigma=\delta_{ik}/3$。

[English] Coordinate second moments: $\int u_i u_k\,d\sigma=\delta_{ik}/3$. -/
theorem coord_moment (i k : Fin 3) :
    (∫ u : Sphere, ((u : Dir) i) * ((u : Dir) k) ∂uniformSphere) = if k = i then 1 / 3 else 0 := by
  by_cases h : k = i
  · subst h
    have hsq : (∫ u : Sphere, ((u : Dir) k) * ((u : Dir) k) ∂uniformSphere)
        = ∫ u : Sphere, ((u : Dir) k) ^ 2 ∂uniformSphere := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      ring
    rw [hsq, coord_moment_diag]
    simp
  · rw [coord_moment_offdiag (Ne.symm h)]
    simp [h]

/-- 【中文】均匀球面测度的二阶矩：对任意 $a\in\mathbb{R}^3$，
$\int\langle u,a\rangle^2\,d\sigma(u)=\Vert a\Vert^2/3$。证明：把 $a$ 按标准正交基展开，
$\langle u,a\rangle=\sum_i a_i u_i$，平方后逐项积分并用 `coord_moment`。

[English] Second moment of the uniform sphere measure: for any $a\in\mathbb{R}^3$,
$\int\langle u,a\rangle^2\,d\sigma(u)=\Vert a\Vert^2/3$. Proof: expand $a$ in the standard
orthonormal basis, $\langle u,a\rangle=\sum_i a_i u_i$, square, integrate term by term and use
`coord_moment`. -/
theorem second_moment (a : Dir) :
    (∫ u : Sphere, ⟪(u : Dir), a⟫ ^ 2 ∂uniformSphere) = ‖a‖ ^ 2 / 3 := by
  have hexp : ∀ u : Sphere, ⟪(u : Dir), a⟫ = ∑ i, (a i) * ((u : Dir) i) := by
    intro u
    simp [PiLp.inner_apply]
  have hint : ∀ i j : Fin 3, Integrable
      (fun u : Sphere => (a i * (u : Dir) i) * (a j * (u : Dir) j)) uniformSphere :=
    fun i j => continuous_integrable (((continuous_const).mul (continuous_coord i)).mul
      ((continuous_const).mul (continuous_coord j)))
  have hterm : ∀ i j : Fin 3, (∫ u : Sphere, (a i * (u : Dir) i) * (a j * (u : Dir) j)
      ∂uniformSphere) = (if j = i then 1 / 3 else 0) * (a i * a j) := by
    intro i j
    have h1 : ∀ u : Sphere, (a i * (u : Dir) i) * (a j * (u : Dir) j)
        = (a i * a j) * (((u : Dir) i) * ((u : Dir) j)) := fun u => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_const_mul, coord_moment]
    ring
  calc (∫ u : Sphere, ⟪(u : Dir), a⟫ ^ 2 ∂uniformSphere)
      = ∫ u : Sphere, ∑ i, ∑ j, (a i * (u : Dir) i) * (a j * (u : Dir) j) ∂uniformSphere := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro u
        show ⟪(u : Dir), a⟫ ^ 2 = _
        rw [hexp u, sq, Finset.sum_mul_sum]
    _ = ∑ i, ∫ u : Sphere, ∑ j, (a i * (u : Dir) i) * (a j * (u : Dir) j) ∂uniformSphere :=
      integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint i j))
    _ = ∑ i, ∑ j, (∫ u : Sphere, (a i * (u : Dir) i) * (a j * (u : Dir) j) ∂uniformSphere) := by
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ (fun j _ => hint i j)
    _ = ∑ i, ∑ j, (if j = i then 1 / 3 else 0) * (a i * a j) := by
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))
    _ = ∑ i, (1 / 3 : ℝ) * (a i * a i) := by
        simp [ite_mul, Finset.sum_ite_eq']
    _ = ‖a‖ ^ 2 / 3 := by
        rw [← Finset.mul_sum, div_eq_mul_inv]
        simp only [← sq, ← EuclideanSpace.real_norm_sq_eq]
        ring

end Moments

end Kappa2
