/-
  Theory TH-000167 — Noether's Theorem and Conserved Charges from Continuous Symmetry
  Proof module A: the Noether charge conservation theorem and its
  translation/momentum corollary.

  Theory card (English): an infinitesimal variational symmetry of the action
  yields a conserved Noether charge along every Euler–Lagrange solution.

  Theory card (Chinese): 作用量的无穷小变分对称性给出沿每个
  Euler–Lagrange 解守恒的 Noether 荷。

  Main formalized assertions:

  * `noether_charge_conserved`: if `L` is differentiable in both slots along
    the trajectory, the trajectory satisfies the Euler–Lagrange equations,
    the generator `X` is differentiable along the trajectory, and
    `InfinitesimalSymmetry L X` holds, then
    `d/dt NoetherCharge L X q v = 0`.
  * `translation_symmetry_momentum_conserved`: if the Lagrangian has no
    explicit `q` dependence in its `∂L/∂q` partials,
    `Σ_i ∂L/∂q_i = 0`, then the total canonical momentum
    `Σ_i ∂L/∂q̇_i` is conserved.

  主要形式化断言：

  * `noether_charge_conserved`：若 `L` 沿轨道在两个槽位上可微、轨道满足
    Euler–Lagrange 方程、生成元 `X` 沿轨道可微，且
    `InfinitesimalSymmetry L X` 成立，则 `d/dt NoetherCharge L X q v = 0`。
  * `translation_symmetry_momentum_conserved`：若拉格朗日量的
    `∂L/∂q` 偏导数没有显式 `q` 依赖，即 `Σ_i ∂L/∂q_i = 0`，则总正则动量
    `Σ_i ∂L/∂q̇_i` 守恒。
-/
import Definitions

namespace NOETHER

open scoped BigOperators
open Finset

noncomputable section

set_option linter.unusedVariables false

/-- **Noether's theorem (charge conservation).**  Let `L` be a Lagrangian on
`Fin n → ℝ`, `X` a time-independent infinitesimal generator, and let
`q : ℝ → Cfg n` be a trajectory with velocity `v`.  Assume:

* `L` is differentiable in the coordinate slot and in the velocity slot along
  the trajectory (`hLq`, `hLv`);
* `q` satisfies the Euler–Lagrange equations (`hEL`);
* the generator `X` is differentiable along `q` (`hX`);
* `X` is an infinitesimal variational symmetry of `L` (`hsym`);
* `q` is differentiable with derivative `v` (`hq`).

Then the Noether charge `Q(t) = Σ_i (∂L/∂q̇_i)(q(t), v(t), t) X_i(q(t))` has
vanishing time derivative at every time `t`.

**Noether 定理（荷守恒）。** 设 `L` 是 `Fin n → ℝ` 上的拉格朗日量，`X` 是
不含时无穷小生成元，`q : ℝ → Cfg n` 是速度为 `v` 的轨道。假设：

* `L` 沿轨道在坐标槽位与速度槽位上可微（`hLq`、`hLv`）；
* `q` 满足 Euler–Lagrange 方程（`hEL`）；
* 生成元 `X` 沿 `q` 可微（`hX`）；
* `X` 是 `L` 的无穷小变分对称性（`hsym`）；
* `q` 可微且导数为 `v`（`hq`）。

则 Noether 荷
`Q(t) = Σ_i (∂L/∂q̇_i)(q(t), v(t), t) X_i(q(t))`
在每个时刻 `t` 的时间导数为零。 -/
theorem noether_charge_conserved (n : ℕ) (L : Cfg n → Cfg n → ℝ → ℝ) (X : Cfg n → Cfg n)
    (q v : ℝ → Cfg n)
    (hLq : ∀ t, DifferentiableAt ℝ (fun x : Cfg n => L x (v t) t) (q t))
    (hLv : ∀ t, DifferentiableAt ℝ (fun y : Cfg n => L (q t) y t) (v t))
    (hEL : EulerLagrange L q v)
    (hsym : InfinitesimalSymmetry L X)
    (hX : ∀ t, HasFDerivAt X (fderiv ℝ X (q t)) (q t))
    (hq : ∀ t, HasDerivAt q (v t) t) (t : ℝ) :
    HasDerivAt (fun s => NoetherCharge L X (q s) (v s) s) 0 t := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s => partialV L (q s) (v s) s i * X (q s) i)
        (partialQ L (q t) (v t) t i * X (q t) i
          + partialV L (q t) (v t) t i * ((fderiv ℝ X (q t)) (v t) i)) t := by
    intro i
    have h1 : HasDerivAt (fun s => partialV L (q s) (v s) s i)
        (partialQ L (q t) (v t) t i) t := hEL t i
    have h2 : HasDerivAt (fun s => X (q s) i) (((fderiv ℝ X (q t)) (v t)) i) t := by
      have hproj : HasFDerivAt (fun f : Cfg n => f i) (ContinuousLinearMap.proj i) (X (q t)) :=
        hasFDerivAt_apply (𝕜 := ℝ) i (X (q t))
      have hcomp0 : HasFDerivAt ((fun f : Cfg n => f i) ∘ X)
          (((ContinuousLinearMap.proj i).comp (fderiv ℝ X (q t)))) (q t) :=
        hproj.comp (q t) (hX t)
      have hcomp : HasFDerivAt (fun x : Cfg n => X x i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℝ X (q t)))) (q t) := by
        convert hcomp0 using 2
        rfl
      exact hcomp.comp_hasDerivAt t (hq t)
    exact h1.mul h2
  have hsum0 := HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
  have hsum : HasDerivAt (fun s => ∑ i, partialV L (q s) (v s) s i * X (q s) i)
      (∑ i, (partialQ L (q t) (v t) t i * X (q t) i
        + partialV L (q t) (v t) t i * ((fderiv ℝ X (q t)) (v t) i))) t := by
    convert hsum0 using 1
    funext s
    rw [Finset.sum_apply]
  have hzero : (∑ i, (partialQ L (q t) (v t) t i * X (q t) i
        + partialV L (q t) (v t) t i * ((fderiv ℝ X (q t)) (v t) i))) = 0 := by
    rw [Finset.sum_add_distrib]
    exact hsym (q t) (v t) t
  simpa [NoetherCharge, hzero] using hsum

/-- The Fréchet derivative of a constant generator is zero.
    常值生成元的 Fréchet 导数为零。 -/
lemma fderiv_constantGenerator {n : ℕ} (c x : Cfg n) :
    fderiv ℝ (constantGenerator c) x = 0 := by
  change fderiv ℝ (Function.const (Cfg n) c) x = 0
  rw [fderiv_const]
  rfl

/-- **Translation invariance implies momentum conservation.**  If the
Lagrangian's `q`-partials sum to zero for every configuration,
`Σ_i ∂L/∂q_i = 0`, then the constant generator `X = 1` is an infinitesimal
symmetry and the total canonical momentum `Σ_i ∂L/∂q̇_i` is conserved along
every Euler–Lagrange solution.

**平移不变性蕴含动量守恒。** 若拉格朗日量的 `q` 偏导数对每个位形都满足
`Σ_i ∂L/∂q_i = 0`，则常值生成元 `X = 1` 是无穷小对称性，且总正则动量
`Σ_i ∂L/∂q̇_i` 沿每个 Euler–Lagrange 解守恒。 -/
theorem translation_symmetry_momentum_conserved (n : ℕ) (L : Cfg n → Cfg n → ℝ → ℝ)
    (q v : ℝ → Cfg n)
    (hLq : ∀ t, DifferentiableAt ℝ (fun x : Cfg n => L x (v t) t) (q t))
    (hLv : ∀ t, DifferentiableAt ℝ (fun y : Cfg n => L (q t) y t) (v t))
    (hEL : EulerLagrange L q v)
    (htrans : ∀ q v t, ∑ i, partialQ L q v t i = 0)
    (hq : ∀ t, HasDerivAt q (v t) t) (t : ℝ) :
    HasDerivAt (fun s => totalMomentum L (q s) (v s) s) 0 t := by
  have hsym : InfinitesimalSymmetry L (constantGenerator (1 : Cfg n)) := by
    intro q v t
    have hzero : fderiv ℝ (constantGenerator (1 : Cfg n)) q = 0 :=
      fderiv_constantGenerator _ _
    simp [constantGenerator, htrans q v t, hzero]
  have hX : ∀ t, HasFDerivAt (constantGenerator (1 : Cfg n))
      (fderiv ℝ (constantGenerator (1 : Cfg n)) (q t)) (q t) := by
    intro s
    have hzero : fderiv ℝ (constantGenerator (1 : Cfg n)) (q s) = 0 :=
      fderiv_constantGenerator _ _
    rw [hzero]
    simpa [constantGenerator] using (hasFDerivAt_const (𝕜 := ℝ) (1 : Cfg n) (q s))
  have h := noether_charge_conserved n L (constantGenerator (1 : Cfg n)) q v
    hLq hLv hEL hsym hX hq t
  simpa [NoetherCharge, totalMomentum, constantGenerator] using h

end

end NOETHER
