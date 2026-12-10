/-
  Theory TH-000167 — Noether's Theorem and Conserved Charges from Continuous Symmetry
  Proof module B: non-vacuity and separation examples.

  Theory card (English): Noether's theorem assigns a conserved charge to a
  continuous variational symmetry, and the charge is the common origin of
  momentum (and, with other generators, energy and angular momentum)
  conservation.  The theorem is not a claim that every Lagrangian has every
  symmetry.

  Theory card (Chinese): Noether 定理为连续变分对称性指定守恒荷，该荷是动量
  （以及其他生成元下的能量、角动量）守恒的共同来源。该定理并不声称每个
  拉格朗日量都具有所有对称性。

  Formalized checks:

  * `partialV_free`, `partialQ_free`: the free Lagrangian `L = Σ q̇_i²` has
    `∂L/∂q_i = 0` and `∂L/∂q̇_i = q̇_i + q̇_i`.
  * `free_particle_charge_conserved`: for the straight-line trajectory
    `q(t) = p + t u`, the constant generator `X = 1` gives the conserved
    charge `Q = Σ_i (u_i + u_i)`, so the main theorem is instantiated on a
    non-vacuous model.
  * `partialQ_linearPotential`, `partialV_linearPotential`: a linear
    potential `L = Σ a_i q_i` has `∂L/∂q_i = a_i` and `∂L/∂q̇_i = 0`.
  * `linear_potential_breaks_translation`: if `Σ_i a_i ≠ 0`, the constant
    generator is **not** an infinitesimal symmetry, showing that the symmetry
    hypothesis is a genuine restriction.

  形式化检查：

  * `partialV_free`、`partialQ_free`：自由拉格朗日量 `L = Σ q̇_i²` 满足
    `∂L/∂q_i = 0` 与 `∂L/∂q̇_i = q̇_i + q̇_i`。
  * `free_particle_charge_conserved`：对直线轨道 `q(t) = p + t u`，常值生成元
    `X = 1` 给出守恒荷 `Q = Σ_i (u_i + u_i)`，从而主定理在一个非空模型上被
    实例化。
  * `partialQ_linearPotential`、`partialV_linearPotential`：线性势
    `L = Σ a_i q_i` 满足 `∂L/∂q_i = a_i` 与 `∂L/∂q̇_i = 0`。
  * `linear_potential_breaks_translation`：若 `Σ_i a_i ≠ 0`，常值生成元
    **不是**无穷小对称性，说明对称性假设是真正的限制。
-/
import Proofs.Noether

namespace NOETHER

open scoped BigOperators
open Finset

noncomputable section

set_option linter.unusedVariables false

/-- For the free Lagrangian `L = Σ_j q̇_j²`, the `q`-partial vanishes.
    对自由拉格朗日量 `L = Σ_j q̇_j²`，关于 `q` 的偏导数为零。 -/
lemma partialQ_free (n : ℕ) (q v : Cfg n) (t : ℝ) (i : Fin n) :
    partialQ FreeLagrangian q v t i = 0 := by
  simp [partialQ, FreeLagrangian]

/-- For the free Lagrangian `L = Σ_j q̇_j²`, the velocity partial is
`∂L/∂q̇_i = q̇_i + q̇_i`.
    对自由拉格朗日量 `L = Σ_j q̇_j²`，速度偏导数为
    `∂L/∂q̇_i = q̇_i + q̇_i`。 -/
lemma partialV_free (n : ℕ) (q v : Cfg n) (t : ℝ) (i : Fin n) :
    partialV FreeLagrangian q v t i = v i + v i := by
  have hdj : ∀ j : Fin n, HasFDerivAt (fun y : Cfg n => (y j)^2)
      ((v j + v j) • (ContinuousLinearMap.proj j : Cfg n →L[ℝ] ℝ)) v := by
    intro j
    have h := (hasFDerivAt_apply (𝕜 := ℝ) j v).pow 2
    have h2 : (2 : ℕ) • (v j ^ (2 - 1) : ℝ) = v j + v j := by
      norm_num
      ring
    simpa only [pow_two, h2] using h
  have hsum0 := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hdj j)
  have hsum : HasFDerivAt (fun y : Cfg n => ∑ j, (y j)^2)
      (∑ j, (v j + v j) • (ContinuousLinearMap.proj j : Cfg n →L[ℝ] ℝ)) v := by
    convert hsum0 using 1
    funext y
    rw [Finset.sum_apply]
  simp only [partialV, FreeLagrangian]
  rw [hsum.fderiv]
  rw [_root_.sum_apply]
  simp only [ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]; ring
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, mul_zero]
  · intro hi
    simp at hi

/-- **Free-particle charge.**  For `L = Σ q̇_i²` and the straight-line
trajectory `q(t) = p + t u`, the constant generator `X = 1` yields a conserved
Noether charge; the theorem's hypotheses are therefore consistent and the
conservation conclusion is non-vacuous.

**自由粒子荷。** 对 `L = Σ q̇_i²` 与直线轨道 `q(t) = p + t u`，常值生成元
`X = 1` 给出守恒的 Noether 荷；因此定理假设相容，守恒结论非空。 -/
theorem free_particle_charge_conserved (n : ℕ) (p u : Cfg n) (t : ℝ) :
    HasDerivAt (fun s => NoetherCharge FreeLagrangian (constantGenerator (1 : Cfg n))
        (p + s • u) u s) 0 t := by
  let q : ℝ → Cfg n := fun s => p + s • u
  let v : ℝ → Cfg n := fun _ => u
  have hq : ∀ s, HasDerivAt q (v s) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => y • u) ((1 : ℝ) • u) s :=
      (hasDerivAt_id s).smul_const u
    have h2 : HasDerivAt (fun y : ℝ => p + y • u) ((1 : ℝ) • u) s := h1.const_add p
    simpa [q, v, one_smul] using h2
  have hEL : EulerLagrange FreeLagrangian q v := by
    intro s i
    have hconst : HasDerivAt (fun y : ℝ => v y i + v y i) 0 s := by
      have hfun : (fun y : ℝ => v y i + v y i) = fun _ => u i + u i := by
        funext y
        rfl
      rw [hfun]
      exact hasDerivAt_const s (u i + u i)
    simpa [partialV_free, partialQ_free] using hconst
  have hsym : InfinitesimalSymmetry FreeLagrangian (constantGenerator (1 : Cfg n)) := by
    intro q v t
    have hQzero : (∑ i, partialQ FreeLagrangian q v t i * constantGenerator (1 : Cfg n) q i) = 0 := by
      simp [partialQ_free]
    have hVzero : (∑ i, partialV FreeLagrangian q v t i *
        (fderiv ℝ (constantGenerator (1 : Cfg n)) q) v i) = 0 := by
      have hzero : fderiv ℝ (constantGenerator (1 : Cfg n)) q = 0 :=
        fderiv_constantGenerator _ _
      rw [hzero]
      simp
    rw [hQzero, hVzero, add_zero]
  have hX : ∀ t, HasFDerivAt (constantGenerator (1 : Cfg n))
      (fderiv ℝ (constantGenerator (1 : Cfg n)) (q t)) (q t) := by
    intro s
    have hzero : fderiv ℝ (constantGenerator (1 : Cfg n)) (q s) = 0 :=
      fderiv_constantGenerator _ _
    rw [hzero]
    simpa [constantGenerator] using (hasFDerivAt_const (𝕜 := ℝ) (1 : Cfg n) (q s))
  have hLq : ∀ t, DifferentiableAt ℝ (fun x : Cfg n => FreeLagrangian x (v t) t) (q t) := by
    intro s
    simp [FreeLagrangian]
  have hLv : ∀ t, DifferentiableAt ℝ (fun y : Cfg n => FreeLagrangian (q t) y t) (v t) := by
    intro s
    simp only [FreeLagrangian]
    have hsum0 := DifferentiableAt.sum (u := Finset.univ) (fun j _ => by
      simpa using (differentiableAt_apply (𝕜 := ℝ) j (v s)).pow 2)
    convert hsum0 using 1
    funext y
    simp [Finset.sum_apply]
  have h := noether_charge_conserved n FreeLagrangian (constantGenerator (1 : Cfg n)) q v
    hLq hLv hEL hsym hX hq t
  simpa [q, v] using h

/-- For the linear potential Lagrangian `L = Σ_j a_j q_j`, the `q`-partial is
`∂L/∂q_i = a_i`.
    对线性势拉格朗日量 `L = Σ_j a_j q_j`，关于 `q` 的偏导数为
    `∂L/∂q_i = a_i`。 -/
lemma partialQ_linearPotential (n : ℕ) (a q v : Cfg n) (t : ℝ) (i : Fin n) :
    partialQ (LinearPotentialLagrangian a) q v t i = a i := by
  have hdj : ∀ j : Fin n, HasFDerivAt (fun x : Cfg n => a j * x j)
      (a j • (ContinuousLinearMap.proj j : Cfg n →L[ℝ] ℝ)) q := by
    intro j
    exact (hasFDerivAt_apply (𝕜 := ℝ) j q).const_mul (a j)
  have hsum0 := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hdj j)
  have hsum : HasFDerivAt (fun x : Cfg n => ∑ j, a j * x j)
      (∑ j, a j • (ContinuousLinearMap.proj j : Cfg n →L[ℝ] ℝ)) q := by
    convert hsum0 using 1
    funext x
    rw [Finset.sum_apply]
  simp only [partialQ, LinearPotentialLagrangian]
  rw [hsum.fderiv]
  rw [_root_.sum_apply]
  simp only [ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]; ring
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, mul_zero]
  · intro hi
    simp at hi

/-- For the linear potential Lagrangian `L = Σ_j a_j q_j`, the velocity
partial vanishes.
    对线性势拉格朗日量 `L = Σ_j a_j q_j`，关于速度的偏导数为零。 -/
lemma partialV_linearPotential (n : ℕ) (a q v : Cfg n) (t : ℝ) (i : Fin n) :
    partialV (LinearPotentialLagrangian a) q v t i = 0 := by
  simp [partialV, LinearPotentialLagrangian]

/-- **A potential can break translation invariance.**  If `Σ_i a_i ≠ 0`, the
constant generator `X = 1` is not an infinitesimal symmetry of the linear
potential Lagrangian `L = Σ_i a_i q_i`.  This separates the symmetry
hypothesis from the conservation conclusion.

**势场可以破坏平移不变性。** 若 `Σ_i a_i ≠ 0`，常值生成元 `X = 1` 不是线性势
拉格朗日量 `L = Σ_i a_i q_i` 的无穷小对称性。这将对性假设与守恒结论分离。 -/
theorem linear_potential_breaks_translation (n : ℕ) (a : Cfg n) (ha : (∑ i, a i) ≠ 0) :
    ¬ InfinitesimalSymmetry (LinearPotentialLagrangian a) (constantGenerator (1 : Cfg n)) := by
  intro h
  have h0 := h (0 : Cfg n) (0 : Cfg n) 0
  have hsum : (∑ i, a i) = 0 := by
    simpa [partialQ_linearPotential, partialV_linearPotential, constantGenerator] using h0
  exact ha hsum

end

end NOETHER
