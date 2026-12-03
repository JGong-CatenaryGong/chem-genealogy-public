/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Proofs.Checks / 非平凡性与非空性检查模块：具体见证.

  【中文】本模块为主定理提供具体见证（非空性/非平凡性检查）：
  * 尖点：$\zeta=1$ 时 1s Slater 径向因子在核处斜率为 $-1$，s 型 Gaussian 为 0；
  * 解析积分：同中心、$\alpha=\beta=1$ 的重叠积分等于 $\sqrt{\pi/2}$；
  * 展开系数可恢复性：给出一个满足线性无关假设的具体基组（常值函数），并给出一个不满足该假设
    的基组（零函数），说明假设既可满足又必要；
  * 加极化链：`Polarizes g631 g631StarStar` 的具体实例。

  [English] This module provides concrete witnesses for the main theorems (non-vacuity /
  nontriviality checks):
  * cusp: for $\zeta=1$ the 1s Slater radial factor has slope $-1$ at the nucleus, the s-type
    Gaussian has slope 0;
  * analytic integral: the same-center overlap integral with $\alpha=\beta=1$ equals $\sqrt{\pi/2}$;
  * recoverability of the expansion coefficients: a concrete basis satisfying the linear-independence
    hypothesis (a constant function) and one violating it (the zero function), showing that the
    hypothesis is both satisfiable and necessary;
  * polarization chain: the concrete instance `Polarizes g631 g631StarStar`.
-/
import Proofs.Derivation
import Proofs.Properties

namespace BASIS

open scoped BigOperators

/-! ## Cusp witnesses -/

/--
【中文】具体见证：$\zeta=1$ 的 1s Slater 径向因子在核处的斜率为 $-1$。

[English] Concrete witness: the 1s Slater radial factor with $\zeta=1$ has slope $-1$ at the nucleus.
-/
theorem check_sto_cusp_slope : deriv (stoRadial 1 1) 0 = -1 := by
  rw [deriv_stoRadial_one_zero]

/--
【中文】具体见证：s 型 Gaussian 径向因子在核处的斜率为 0。

[English] Concrete witness: the s-type Gaussian radial factor has slope 0 at the nucleus.
-/
theorem check_gto_flat_slope : deriv (gtoRadial 1) 0 = 0 :=
  deriv_gtoRadial_zero 1

/--
【中文】具体见证：单个 GTO（$\alpha=1$、$N=1$）与 1s STO（$\zeta=1$）在核处的斜率确实不同，即主定理
`single_gto_cannot_match_sto_cusp` 的前提可满足、结论非空。

[English] Concrete witness: a single GTO ($\alpha=1$, $N=1$) and a 1s STO ($\zeta=1$) really have
different slopes at the nucleus, i.e. the hypotheses of `single_gto_cannot_match_sto_cusp` are
satisfiable and its conclusion is nonempty.
-/
theorem check_single_gto_cusp_mismatch :
    deriv (fun r : ℝ => (1 : ℝ) * gtoRadial 1 r) 0 ≠ deriv (stoRadial 1 1) 0 :=
  single_gto_cannot_match_sto_cusp 1 1 1 (by norm_num)

/--
【中文】具体见证：一个 3 原初的 s 型收缩 Gaussian（中心 $A=0$）在中心处的斜率与 1s STO 的不同。

[English] Concrete witness: a 3-primitive s-type contracted Gaussian (center $A=0$) has a slope at its
center different from that of the 1s STO.
-/
theorem check_contracted_cusp_mismatch :
    deriv (fun x : ℝ => contractedGauss1D 3 (fun _ => 1) (fun i => (i.val : ℝ) + 1) 0 x) 0 ≠
      deriv (stoRadial 1 1) 0 :=
  contracted_s_gto_cannot_match_sto_cusp 3 (fun _ => 1) (fun i => (i.val : ℝ) + 1) 0 1 (by norm_num)

/-! ## Analytic-integral witnesses -/

/--
【中文】具体见证：同中心（$A=B=0$）、$\alpha=\beta=1$ 的重叠积分等于 $\sqrt{\pi/2}$，即闭式确实给出
数值结果。

[English] Concrete witness: the same-center ($A=B=0$) overlap integral with $\alpha=\beta=1$ equals
$\sqrt{\pi/2}$, i.e. the closed form really yields a numerical value.
-/
theorem check_overlap_same_center :
    ∫ x : ℝ, gauss1D 1 x * gauss1D 1 x = Real.sqrt (Real.pi / 2) := by
  have h := gauss1D_overlap_integral 1 1 0 0 (by norm_num) (by norm_num)
  have hL : (∫ x : ℝ, gauss1D 1 x * gauss1D 1 x) =
      (∫ x : ℝ, gauss1D 1 (x - 0) * gauss1D 1 (x - 0)) := by
    simp only [sub_zero]
  rw [hL, h]
  have h1 : (Real.pi : ℝ) / (1 + 1) = Real.pi / 2 := by norm_num
  have h2 : -((1 : ℝ) * 1 / (1 + 1)) * (0 - 0) ^ 2 = 0 := by norm_num
  rw [h1, h2, Real.exp_zero, mul_one]

/--
【中文】具体见证：中心相距 1（$A=0$、$B=1$）、$\alpha=\beta=1$ 的重叠积分等于
$\sqrt{\pi/2}\,\exp(-1/2)$，即前置因子随中心距离衰减。

[English] Concrete witness: the overlap integral with centers 1 apart ($A=0$, $B=1$) and
$\alpha=\beta=1$ equals $\sqrt{\pi/2}\,\exp(-1/2)$, i.e. the prefactor decays with the distance between
the centers.
-/
theorem check_overlap_shifted :
    ∫ x : ℝ, gauss1D 1 x * gauss1D 1 (x - 1) =
      Real.sqrt (Real.pi / 2) * Real.exp (-(1 / 2 : ℝ)) := by
  have h := gauss1D_overlap_integral 1 1 0 1 (by norm_num) (by norm_num)
  have hL : (∫ x : ℝ, gauss1D 1 x * gauss1D 1 (x - 1)) =
      (∫ x : ℝ, gauss1D 1 (x - 0) * gauss1D 1 (x - 1)) := by
    simp only [sub_zero]
  rw [hL, h]
  have h1 : (Real.pi : ℝ) / (1 + 1) = Real.pi / 2 := by norm_num
  have h2 : -((1 : ℝ) * 1 / (1 + 1)) * (0 - 1) ^ 2 = -(1 / 2 : ℝ) := by norm_num
  rw [h1, h2]

/-! ## Expansion-coefficient recoverability witnesses -/

/--
【中文】一个具体的单函数基组：位于原点的原子上、恒等于 1 的基函数。

[English] A concrete one-function basis: the basis function equal to 1 everywhere, on an atom at the
origin.
-/
def constBasis : AtomCenteredBasis 1 where
  funcs := fun _ => { center := fun _ => 0, eval := fun _ => 1 }

/--
【中文】`constBasis` 的基函数线性无关。

[English] The function of `constBasis` is linearly independent.
-/
theorem constBasis_linearIndependent :
    LinearIndependent ℝ (fun i => (constBasis.funcs i).eval) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg (fun _ => 0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_one,
    constBasis, mul_one] at h
  have hi : i = 0 := by
    ext
    have := i.isLt
    omega
  rw [hi]
  exact h

/--
【中文】具体见证：`expandMO_injective` 的线性无关假设可满足（常值基函数），故该定理非空。

[English] Concrete witness: the linear-independence hypothesis of `expandMO_injective` is satisfiable
(the constant basis function), so the theorem is nonempty.
-/
theorem check_expandMO_injective_witness : Function.Injective (expandMO constBasis) :=
  expandMO_injective constBasis constBasis_linearIndependent

/--
【中文】具体见证：常值基组上系数为 `a` 的展开在原点取值为 `a`。

[English] Concrete witness: on the constant basis, the expansion with coefficient `a` has value `a` at
the origin.
-/
theorem check_expandMO_constBasis_value (a : ℝ) :
    expandMO constBasis (fun _ => a) (fun _ => 0) = a := by
  simp [expandMO, constBasis]

/--
【中文】一个具体的单函数基组，其基函数恒为零（线性相关）。

[English] A concrete one-function basis whose basis function is identically zero (linearly dependent).
-/
def zeroBasis : AtomCenteredBasis 1 where
  funcs := fun _ => { center := fun _ => 0, eval := fun _ => 0 }

/--
【中文】具体见证：线性无关假设是必要的——在 `zeroBasis` 上两个不同的系数向量给出同一个（零）分子轨道，
故 `expandMO` 不是单射。

[English] Concrete witness: the linear-independence hypothesis is necessary — on `zeroBasis` two
different coefficient vectors give the same (zero) molecular orbital, so `expandMO` is not injective.
-/
theorem check_linear_independence_necessary :
    ∃ c c' : Fin 1 → ℝ, c ≠ c' ∧ expandMO zeroBasis c = expandMO zeroBasis c' := by
  refine ⟨fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · funext r
    simp [expandMO, zeroBasis]

/-! ## Polarization-chain witness -/

/--
【中文】具体见证：6-31G 经两次加极化得到 6-31G**（`Polarizes` 的传递性实例）。

[English] Concrete witness: two polarization augmentations take 6-31G to 6-31G** (an instance of the
transitivity of `Polarizes`).
-/
theorem check_polarization_chain : Polarizes g631 g631StarStar :=
  polarizes_trans g631_polarizes_g631Star g631Star_polarizes_g631StarStar

/--
【中文】具体见证：6-31G、6-31G*、6-31G** 的内层与价层原初 GTO 总数都是 10，极化函数个数分别为 0、1、2。

[English] Concrete witness: 6-31G, 6-31G* and 6-31G** all use 10 primitive GTOs in their core and
valence shells, with 0, 1 and 2 polarization functions respectively.
-/
theorem check_named_basis_counts :
    g631.totalPrimitives = 10 ∧ g631Star.totalPrimitives = 10 ∧ g631StarStar.totalPrimitives = 10 ∧
      g631.nPolarization = 0 ∧ g631Star.nPolarization = 1 ∧ g631StarStar.nPolarization = 2 := by
  decide

end BASIS
