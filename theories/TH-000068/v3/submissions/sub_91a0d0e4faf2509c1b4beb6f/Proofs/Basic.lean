/-
  耦合簇理论（TH-000068）—— 证明层（接口与代数结构）

  中文：本文件给出振幅–参考能量投影的代数结构引理：$t_1$ 的线性复合、$t_2$ 的线性复合、
  $t_1\otimes t_1$ 的二次复合（簇乘积的极化恒等式），以及零振幅引理。
  英文：Algebraic structure lemmas for the amplitude–reference-energy projections: linearity in
  $t_1$, linearity in $t_2$, the quadratic $t_1 \otimes t_1$ contraction (polarization identity of
  the cluster product) and the zero-amplitude lemmas.
-/
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Fintype.Basic
import Definitions
import Mathlib.Basic.Real.Basic

namespace ChemLean.Theory.CoupledCluster

open Finset

noncomputable section

variable {n m : ℕ}

/-! ### 振幅相加的分量 / Components of a summed amplitude -/

/-- 相加后 $t_1$ 分量逐点相加。 / The $t_1$ component of a sum is pointwise additive. -/
lemma add_f1_apply (u v : Amp n m) (a : Fin n) : (u + v).f1 a = u.f1 a + v.f1 a := rfl

/-- 相加后 $t_2$ 分量逐点相加。 / The $t_2$ component of a sum is pointwise additive. -/
lemma add_f2_apply (u v : Amp n m) (a b : Fin n) : (u + v).f2 a b = u.f2 a b + v.f2 a b := rfl

/-! ### 线性复合 / Linear contractions -/

/-- $t_1$ 的线性复合可加：$\sum_{ka} H_{ka}(t^a+u^a) = \sum_{ka} H_{ka}t^a + \sum_{ka} H_{ka}u^a$。
    The contraction in $t_1$ is additive. -/
theorem f1lin_add (M : CCModel n m) (u v : Amp n m) :
    M.f1lin (u + v) = M.f1lin u + M.f1lin v := by
  unfold CCModel.f1lin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [add_f1_apply]; ring

/-- $t_2$ 的线性复合可加。 / The contraction in $t_2$ is additive. -/
theorem f2lin_add (M : CCModel n m) (u v : Amp n m) :
    M.f2lin (u + v) = M.f2lin u + M.f2lin v := by
  unfold CCModel.f2lin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [add_f2_apply]; ring

/-! ### 二次复合 / The quadratic contraction -/

/-- 二次复合的极化恒等式（簇乘积结构）：令 $C(u,v)=\sum_{kab}H_{kab}u^a v^b$，
    $$2\,\mathrm{quad}(u+v) = 2\,\mathrm{quad}(u) + 2\,\mathrm{quad}(v) + 2\,(C(u,v)+C(v,u)).$$
    该恒等式表明 $t_1\otimes t_1$ 项不可加（含交叉项），因此尺寸一致性只对线性部分成立。
    Polarization identity for the quadratic cluster product; it shows the $t_1\otimes t_1$ term
    is *not* additive (it has cross terms), so additivity holds only for the linear part. -/
theorem f2quad_polarize (M : CCModel n m) (u v : Amp n m) :
    2 * M.f2quad (u + v) =
      2 * M.f2quad u + 2 * M.f2quad v
        + 2 * (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * v.f1 b))
        + 2 * (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * u.f1 b)) := by
  have hrow : ∀ (k : Fin m) (a : Fin n),
      (∑ b : Fin n, M.H2 k (a, b) * ((u.f1 a + v.f1 a) * (u.f1 b + v.f1 b)))
        = (∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * u.f1 b))
          + (∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * v.f1 b))
          + (∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * v.f1 b))
          + (∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * u.f1 b)) := by
    intro k a
    rw [show (∑ x : Fin n, M.H2 k (a, x) * ((u.f1 a + v.f1 a) * (u.f1 x + v.f1 x)))
        = ∑ x : Fin n, (((M.H2 k (a, x) * (u.f1 a * u.f1 x)
          + M.H2 k (a, x) * (v.f1 a * v.f1 x))
          + M.H2 k (a, x) * (u.f1 a * v.f1 x))
          + M.H2 k (a, x) * (v.f1 a * u.f1 x))
        from Finset.sum_congr rfl (fun x _ => by ring)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hAA : (∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n,
        M.H2 x (x_1, x_2) * ((u.f1 x_1 + v.f1 x_1) * (u.f1 x_2 + v.f1 x_2)))
      = (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * u.f1 b))
        + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * v.f1 b))
        + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * v.f1 b))
        + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * u.f1 b)) := by
    have h2 : (∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n,
          M.H2 x (x_1, x_2) * ((u.f1 x_1 + v.f1 x_1) * (u.f1 x_2 + v.f1 x_2)))
        = ∑ x : Fin m, ∑ x_1 : Fin n,
            ((∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (u.f1 x_1 * u.f1 x_2))
          + (∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (v.f1 x_1 * v.f1 x_2))
          + (∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (u.f1 x_1 * v.f1 x_2))
          + (∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (v.f1 x_1 * u.f1 x_2))) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x_1 _ => hrow x x_1))
    have h3 : (∑ x : Fin m, ∑ x_1 : Fin n,
          ((∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (u.f1 x_1 * u.f1 x_2))
          + (∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (v.f1 x_1 * v.f1 x_2))
          + (∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (u.f1 x_1 * v.f1 x_2))
          + (∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (v.f1 x_1 * u.f1 x_2))))
        = (∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (u.f1 x_1 * u.f1 x_2))
          + (∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (v.f1 x_1 * v.f1 x_2))
          + (∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (u.f1 x_1 * v.f1 x_2))
          + (∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n, M.H2 x (x_1, x_2) * (v.f1 x_1 * u.f1 x_2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib])
    rw [h2, h3]
  have hfin : M.f2quad (u + v) = ∑ k : Fin m,
      ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * ((u.f1 a + v.f1 a) * (u.f1 b + v.f1 b)) := rfl
  have hA : M.f2quad u = (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n,
      M.H2 k (a, b) * (u.f1 a * u.f1 b)) := rfl
  have hB : M.f2quad v = (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n,
      M.H2 k (a, b) * (v.f1 a * v.f1 b)) := rfl
  rw [hfin, hAA, hA, hB]
  ring

/-! ### 零振幅 / Zero amplitude -/

/-- 显式样本模型：$m\times l$ 的 $H_1$、$H_2$ 为常数块，其余为零。 / Reference sample model with
    constant $H_1$, $H_2$ blocks. -/
def sampleModel (m l : ℕ) (c1 c2 : ℝ) : CCModel l m :=
  { H0 := 0, H1 := fun _ _ => c1, H2 := fun _ _ => c2, Hexc := 0 }

/-- 1×1 真空振幅：$t_1 = t_2 = 0$ 之外所有分量均为单点集上的零。 / Unit amplitude on `Fin 1`. -/
def unitVacuum : Amp 1 1 := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩

/-- 样本模型上单位 $t_2 = |00\rangle$ 的二次复合：$\mathrm{quad} = c_2$（单点求和）。
    Quadratic contraction of the sample model on $t_2 = |00\rangle$, equal to $c_2$. -/
theorem sampleModel_f2lin_e11 (c1 c2 : ℝ) :
    (sampleModel 1 1 c1 c2).f2lin (Amp.double (0 : Fin 1) (0 : Fin 1)) = c2 := by
  unfold CCModel.f2lin
  simp [sampleModel, Amp.double]

/-- 零振幅上 $t_1$ 的线性复合为零。 / The $t_1$-contraction vanishes on the zero amplitude. -/
theorem f1lin_zero (M : CCModel n m) : M.f1lin (Amp.zero) = 0 := by
  unfold CCModel.f1lin
  refine Finset.sum_eq_zero (fun k _ => ?_)
  refine Finset.sum_eq_zero (fun a _ => ?_)
  simp [Amp.zero]

/-- 零振幅上 $t_2$ 的线性复合为零。 / The $t_2$-contraction vanishes on the zero amplitude. -/
theorem f2lin_zero (M : CCModel n m) : M.f2lin (Amp.zero) = 0 := by
  unfold CCModel.f2lin
  refine Finset.sum_eq_zero (fun k _ => ?_)
  refine Finset.sum_eq_zero (fun a _ => ?_)
  refine Finset.sum_eq_zero (fun b _ => ?_)
  simp [Amp.zero]

/-- 零振幅上二次复合为零。 / The quadratic contraction vanishes on the zero amplitude. -/
theorem f2quad_zero (M : CCModel n m) : M.f2quad (Amp.zero) = 0 := by
  unfold CCModel.f2quad
  refine Finset.sum_eq_zero (fun k _ => ?_)
  refine Finset.sum_eq_zero (fun a _ => ?_)
  refine Finset.sum_eq_zero (fun b _ => ?_)
  simp [Amp.zero]

/-- (T) 加性修正项为零时 CCSD(T) 总量等于 CCSD 总量（结构引理）。
    Structural lemma for the additive (T) correction. -/
theorem ccEnergyT_zero_term (M : CCModel n m) (t : Amp n m) :
    (M.ccEnergyT (fun _ => (0 : ℝ)) t).val = (M.ccEnergy t).val := by
  unfold CCModel.ccEnergyT CCModel.ccEnergy CCModel.hfEnergy ChemLean.Kernel.Quantity.add
  ring

end

end ChemLean.Theory.CoupledCluster
