/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Calculus module: Fermat's interior-extremum theorem in the form needed
  by the card's claim "minimizing V gives an equilibrium geometry", and
  the equilibrium theorem for the steric energy.

  Key content:
  * `hasDerivAt_eq_zero_of_isLocalMin` — Fermat's lemma for `ℝ → ℝ`:
    at a local minimum every existing derivative vanishes.  The proof is
    a one-sided limit argument (`HasDerivAt.tendsto_slope_zero_right/left`
    plus sign persistence of limits), not a definitional unfolding.
  * `continuous_updateVec`, `continuous_updateCoord` — the coordinate
    displacement maps are continuous, so a local minimum of `V` pulls back
    to a local minimum of every coordinate slice
    (`isLocalMin_comp_updateCoord`).
  * `isEquilibrium_of_isLocalMin` — if `x` is a local minimizer of the
    steric energy and every coordinate slice is differentiable at `x`,
    then `x` is an equilibrium geometry (all `3|ι|` coordinate
    derivatives vanish).  The differentiability hypotheses are explicit
    theorem assumptions; their satisfiability is demonstrated by the
    concrete witness in `Statements.lean`.  The card's claim is
    formalized exactly under these hypotheses and in no stronger form.
  * `dist_vec_eq_sqrt` and `differentiableAt_dist_updateVec` — the
    differentiability of the atomic-distance slice at noncoincident
    configurations, used to discharge the differentiability hypotheses
    for the concrete witness.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter WithLp

namespace MM

/-- 费马内点定理（一维，中文）：若 `f` 在 `x` 处可导且 `x` 是局部极小点，
则导数为零。证明用单侧斜率极限的符号保持性：右极限非负、左极限非正。

Fermat's interior extremum theorem in one variable: if `f` is
differentiable at `x` and `x` is a local minimum, the derivative is zero.
The proof is the one-sided limit argument — the right slope limit is
nonnegative and the left slope limit is nonpositive — not a definitional
unfolding. -/
theorem hasDerivAt_eq_zero_of_isLocalMin {f : ℝ → ℝ} {x f' : ℝ}
    (h : HasDerivAt f f' x) (hm : IsLocalMin f x) : f' = 0 := by
  have hc : Continuous (fun t : ℝ => x + t) := continuous_const.add continuous_id
  have hcont : Tendsto (fun t : ℝ => x + t) (nhds 0) (nhds x) := by
    have h : Tendsto (fun t : ℝ => x + t) (nhds 0) (nhds (x + 0)) :=
      (hc.continuousAt (x := 0)).tendsto
    rwa [add_zero] at h
  have hev : ∀ᶠ y in nhds x, f x ≤ f y := hm
  have hmin : ∀ᶠ t in (nhds (0:ℝ)), f x ≤ f (x + t) :=
    hcont.eventually hev
  have hge : 0 ≤ f' := by
    refine ge_of_tendsto h.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, hmin.filter_mono (nhdsWithin_le_nhds)]
      with t ht hmin_t
    simp only [smul_eq_mul]
    exact mul_nonneg (le_of_lt (inv_pos.2 ht)) (sub_nonneg.2 hmin_t)
  have hle : f' ≤ 0 := by
    refine le_of_tendsto h.tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin, hmin.filter_mono (nhdsWithin_le_nhds)]
      with t ht hmin_t
    simp only [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (inv_lt_zero.mpr ht))
      (sub_nonneg.2 hmin_t)
  exact le_antisymm hle hge

/-- 坐标替换连续性（中文）：固定向量 `v`、坐标 `c`，`t ↦ updateVec v c t`
连续（分量为恒同或常值）。

Continuity of the coordinate replacement: for fixed `v` and `c`, the map
`t ↦ updateVec v c t` is continuous (each component is the identity or a
constant). -/
theorem continuous_updateVec (v : Vec) (c : Fin 3) :
    Continuous (fun t : ℝ => updateVec v c t) := by
  refine ((PiLp.continuous_toLp _ _).comp ?_)
  have hcomp : Continuous (Function.update (ofLp v) c) := by
    have hfun : Function.update (ofLp v) c
        = fun (t : ℝ) (k : Fin 3) => if k = c then t else v k := by
      funext t k
      simp [Function.update_apply]
    rw [hfun]
    exact continuous_pi fun k => by
      by_cases hk : k = c
      · have heq : (fun t : ℝ => (if k = c then t else v k)) = (fun t : ℝ => t) := by
          simp [hk]
        rw [heq]
        exact continuous_id
      · have heq : (fun t : ℝ => (if k = c then t else v k)) = (fun _ : ℝ => v k) := by
          simp [hk]
        rw [heq]
        exact continuous_const
  exact hcomp

/-- 坐标位移连续性（中文）：固定构型 `x`、原子 `i`、坐标 `c`，
`t ↦ updateCoord x i c t` 连续。

Continuity of the coordinate displacement: for fixed configuration `x`,
atom `i` and coordinate `c`, the map `t ↦ updateCoord x i c t` is
continuous. -/
theorem continuous_updateCoord {ι : Type*} [DecidableEq ι] (x : Pos ι) (i : ι) (c : Fin 3) :
    Continuous (fun t : ℝ => updateCoord x i c t) := by
  have hmain : Continuous (updateCoord x i c) := by
    have hfun : (updateCoord x i c)
        = fun (t : ℝ) (j : ι) => if j = i then updateVec (x i) c t else x j := by
      funext t j
      by_cases hj : j = i
      · subst hj
        simp [updateCoord_apply_self]
      · have hif : (if j = i then updateVec (x i) c t else x j) = x j := by
          simp [hj]
        rw [hif]
        exact updateCoord_apply_of_ne x i j c t hj
    rw [hfun]
    exact continuous_pi fun j => by
      by_cases hj : j = i
      · have heq : (fun t : ℝ => (if j = i then updateVec (x i) c t else x j))
            = (fun t : ℝ => updateVec (x i) c t) := by
          simp [hj]
        rw [heq]
        exact continuous_updateVec _ _
      · have heq : (fun t : ℝ => (if j = i then updateVec (x i) c t else x j))
            = (fun _ : ℝ => x j) := by
          simp [hj]
        rw [heq]
        exact continuous_const
  exact hmain

/-- 局部极小沿坐标切片的回拉（中文）：若 `V` 在 `x` 处取局部极小，则
`V ∘ (updateCoord x i c ·)` 在 `(x i) c` 处取局部极小。

Pullback of the local minimum along a coordinate slice: if `V` has a
local minimum at `x`, then `V ∘ (updateCoord x i c ·)` has a local
minimum at `(x i) c`. -/
theorem isLocalMin_comp_updateCoord {ι : Type*} [DecidableEq ι] (ff : ForceField ι)
    {x : Pos ι} (hmin : IsLocalMin (stericEnergy ff) x) (i : ι) (c : Fin 3) :
    IsLocalMin (fun t => stericEnergy ff (updateCoord x i c t)) ((x i) c) := by
  have hcont : ContinuousAt (fun t : ℝ => updateCoord x i c t) ((x i) c) :=
    (continuous_updateCoord x i c).continuousAt
  have hev : ∀ᶠ y in nhds x, stericEnergy ff x ≤ stericEnergy ff y := hmin
  have h2 : Filter.Tendsto (fun t : ℝ => updateCoord x i c t)
      (nhds ((x i) c)) (nhds x) := by
    have h3 := hcont.tendsto
    rw [updateCoord_at_t0] at h3
    exact h3
  have hev2 : ∀ᶠ t in nhds ((x i) c),
      stericEnergy ff x ≤ stericEnergy ff (updateCoord x i c t) :=
    h2.eventually hev
  show ∀ᶠ t in nhds ((x i) c),
      stericEnergy ff (updateCoord x i c ((x i) c))
        ≤ stericEnergy ff (updateCoord x i c t)
  rw [updateCoord_at_t0]
  exact hev2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- 主定理一（平衡构型，中文）：若 `x` 是位阻能的局部极小点，且每个原子
坐标切片 `t ↦ V(updateCoord x i c t)` 在 `(x i) c` 处可导，则 `x` 是平衡
构型：全部 `3|ι|` 个坐标导数为零。这是卡片「对核坐标极小化 V 即得平衡
几何构型」的形式化对应。可导性是显式定理假设，其可满足性由具体 witness
示例证明。证明由费马内点定理逐坐标完成，非定义展开。

Primary theorem (equilibrium): if `x` is a local minimizer of the steric
energy and every atomic coordinate slice
`t ↦ V(updateCoord x i c t)` is differentiable at `(x i) c`, then `x` is
an equilibrium geometry: all `3|ι|` coordinate derivatives vanish.  This
formalizes the card's claim that minimizing `V` with respect to the
nuclear coordinates gives an equilibrium geometry.  Differentiability is
an explicit theorem hypothesis whose satisfiability is demonstrated by
the concrete witness.  The proof applies Fermat's lemma coordinate by
coordinate — not a definitional unfolding. -/
theorem isEquilibrium_of_isLocalMin (ff : ForceField ι) {x : Pos ι}
    (hmin : IsLocalMin (stericEnergy ff) x)
    (hd : ∀ (i : ι) (c : Fin 3),
      DifferentiableAt ℝ (fun t => stericEnergy ff (updateCoord x i c t)) ((x i) c)) :
    IsEquilibriumGeometry ff x := by
  intro i c
  have hFermat := hasDerivAt_eq_zero_of_isLocalMin
    ((hd i c).hasDerivAt) (isLocalMin_comp_updateCoord ff hmin i c)
  exact (hd i c).hasDerivAt.congr_deriv hFermat

/-! ## Differentiability of the distance slice -/

/-- 向量距离的分量公式（中文）：`dist a b = √(∑_k (a_k − b_k)²)`。

Component formula for the distance on `Vec`:
`dist a b = √(∑_k (a_k − b_k)²)`. -/
lemma dist_vec_eq_sqrt (a b : Vec) : dist a b = Real.sqrt (∑ k : Fin 3, (a k - b k) ^ 2) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by
    rw [Real.norm_eq_abs, sq_abs]
    rfl)

/-- 距离切片可导性（中文）：若 `u₀ ≠ v`，则
`t ↦ dist (updateVec u₀ c t) v` 在 `(u₀) c` 处可导——这是距离函数在
非重合构型处光滑性的坐标切片形式，用于为具体 witness 卸下可导性假设。

Differentiability of the distance slice: if `u₀ ≠ v`, then
`t ↦ dist (updateVec u₀ c t) v` is differentiable at `(u₀) c` — the
coordinate-slice form of smoothness of the distance away from coincident
configurations, used to discharge the differentiability hypotheses for
the concrete witness. -/
theorem differentiableAt_dist_updateVec {u₀ : Vec} {c : Fin 3} {v : Vec} (hne : u₀ ≠ v) :
    DifferentiableAt ℝ (fun t => dist (updateVec u₀ c t) v) ((u₀) c) := by
  -- the slice is a sum of squares of affine functions of t, under a sqrt
  have hdsummand : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun t => ((if k = c then t else u₀ k) - v k) ^ 2) ((u₀) c) := by
    intro k
    by_cases hk : k = c
    · have heq : (fun t : ℝ => ((if k = c then t else u₀ k) - v k) ^ 2)
          = (fun t : ℝ => (t - v k) ^ 2) := by simp [hk]
      rw [heq]
      exact DifferentiableAt.fun_pow
        (differentiableAt_id.sub (differentiableAt_const _)) 2
    · have heq : (fun t : ℝ => ((if k = c then t else u₀ k) - v k) ^ 2)
          = (fun t : ℝ => (u₀ k - v k) ^ 2) := by simp [hk]
      rw [heq]
      exact DifferentiableAt.fun_pow (differentiableAt_const _) 2
  have hsum : DifferentiableAt ℝ
      (fun t : ℝ => ∑ k : Fin 3, ((if k = c then t else u₀ k) - v k) ^ 2) ((u₀) c) := by
    refine DifferentiableAt.congr_of_eventuallyEq
      (DifferentiableAt.sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) => hdsummand k)) ?_
    exact Filter.Eventually.of_forall (fun t => by
      simp only [Finset.sum_apply])
  -- the radicand is strictly positive at (u₀) c since u₀ ≠ v
  have hsumpos : 0 < ∑ k : Fin 3, ((u₀ k - v k) ^ 2) := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ofLp u₀ k ≠ ofLp v k :=
      not_forall.1 (fun hcon => hne (WithLp.ofLp_injective 2 (funext hcon)))
    exact Finset.sum_pos' (fun k _ => sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_iff.2 (sub_ne_zero.2 hk)⟩
  have hsqrtdiff : DifferentiableAt ℝ
      (fun t : ℝ => Real.sqrt (∑ k : Fin 3, ((if k = c then t else u₀ k) - v k) ^ 2))
      ((u₀) c) := by
    have hrad : (∑ k : Fin 3, ((if k = c then (u₀) c else u₀ k) - v k) ^ 2)
        = ∑ k : Fin 3, ((u₀ k - v k) ^ 2) := by
      exact Finset.sum_congr rfl (fun k _ => by
        by_cases hk : k = c
        · rw [hk]
          simp
        · simp [hk])
    have hsqrt : DifferentiableAt ℝ Real.sqrt
        (∑ k : Fin 3, ((if k = c then (u₀) c else u₀ k) - v k) ^ 2) := by
      rw [hrad]
      exact (Real.hasDerivAt_sqrt (ne_of_gt hsumpos)).differentiableAt
    exact DifferentiableAt.comp ((u₀) c) hsqrt hsum
  refine hsqrtdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
  show dist (updateVec u₀ c t) v
      = Real.sqrt (∑ k : Fin 3, ((if k = c then t else u₀ k) - v k) ^ 2)
  rw [dist_vec_eq_sqrt]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by rw [updateVec_apply])

end MM
