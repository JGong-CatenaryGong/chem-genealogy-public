/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Statements module / 定理陈述模块.

  Theory Card (statement_zh): 分子轨道按以原子为中心的有限基组展开。Slater型轨道形如
  $\chi=Nr^{n-1}e^{-\zeta r}Y_{l}^{m}(\theta,\phi)$，n为主量子数，ζ为指数；Gaussian型轨道形如
  $g=Nx^{l}y^{m}z^{n}e^{-\alpha r^{2}}$，便于解析计算标准的分子单电子与双电子积分。单个GTO在核附近
  不能很好模仿STO，故采用收缩基组：STO-3G（每个STO用3个GTO拟合）、分裂价层6-31G（内层用6个GTO
  收缩成的一个函数，价层用3+1两个函数），以及加极化函数的6-31G*（重原子加d函数）或6-31G**
  （H再加p函数）。

  Theory Card (statement_en): Molecular orbitals are expanded in finite basis sets of atom-centered
  functions. A Slater-type orbital has the form $\chi = N r^{n-1}e^{-\zeta r}Y_{l}^{m}(\theta,\phi)$
  with principal quantum number n and exponent ζ; a Gaussian-type orbital has the form
  $g = N x^{l}y^{m}z^{n}e^{-\alpha r^{2}}$, which permits analytical evaluation of the standard
  molecular one- and two-electron integrals. Because a single GTO poorly mimics an STO near the
  nucleus, contracted sets are used: STO-3G (each STO fitted by 3 GTOs), split-valence 6-31G (core
  represented by one contracted function of 6 GTOs, valence by two functions of 3 and 1 GTOs), and
  polarization-augmented 6-31G* (d functions on heavy atoms) or 6-31G** (also p functions on H).

  本模块把卡片陈述整理为定理级声明；证明见 `Proofs.Derivation`、`Proofs.Properties`、
  `Proofs.Checks`。
  This module packages the card's statements as theorem-level declarations; the proofs live in
  `Proofs.Derivation`, `Proofs.Properties` and `Proofs.Checks`.
-/
import Proofs

namespace BASIS

open scoped BigOperators

/-! ## Primary card statement -/

/--
【中文】主定理（卡片：单个GTO在核附近不能很好模仿STO，故采用收缩基组）：对任意 Gaussian 指数
$\alpha$、任意归一化常数 $N$ 与任意 $\zeta>0$，单个 s 型 GTO $N e^{-\alpha r^2}$ 在核处（$r=0$）的
径向斜率都不等于 1s Slater 径向因子 $e^{-\zeta r}$ 在核处的斜率。唯一的假设是 $\zeta>0$，与卡片
“n为主量子数、ζ为指数”的指数正性一致。

[English] Primary theorem (card: because a single GTO poorly mimics an STO near the nucleus, contracted
sets are used): for any Gaussian exponent $\alpha$, any normalization constant $N$ and any
$\zeta>0$, the radial slope of a single s-type GTO $N e^{-\alpha r^2}$ at the nucleus ($r=0$) differs
from the slope of the 1s Slater radial factor $e^{-\zeta r}$ there. The only hypothesis is
$\zeta>0$, matching the positivity of the exponent in the card.
-/
theorem sto_cusp_not_matched_by_single_gto (α N ζ : ℝ) (hζ : 0 < ζ) :
    deriv (fun r : ℝ => N * gtoRadial α r) 0 ≠ deriv (stoRadial 1 ζ) 0 :=
  single_gto_cannot_match_sto_cusp α N ζ hζ

/-! ## Contractions do not restore the cusp -/

/--
【中文】有限个以原子为中心的 s 型 Gaussian 原初的收缩组合（任意原初个数、任意系数、任意指数）在其
中心处的径向斜率仍为 0，因此同样不能重现 1s STO 在核处的斜率。

[English] A finite contracted combination of atom-centered s-type Gaussian primitives (any number of
primitives, any coefficients, any exponents) still has radial slope 0 at its center, so it cannot
reproduce the slope of a 1s STO at the nucleus either.
-/
theorem contracted_s_gto_cusp_not_matched (k : ℕ) (coef expo : Fin k → ℝ) (A ζ : ℝ) (hζ : 0 < ζ) :
    deriv (fun x : ℝ => contractedGauss1D k coef expo A x) A ≠ deriv (stoRadial 1 ζ) 0 :=
  contracted_s_gto_cannot_match_sto_cusp k coef expo A ζ hζ

/-! ## GTO integrals are analytic -/

/--
【中文】卡片“GTO 便于解析计算标准分子单电子积分”的代表性实例：两个 s 型 GTO（中心 $A$、$B$，指数
$\alpha>0$、$\beta>0$）的重叠积分有闭式
$\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$。

[English] Representative instance of the card's statement that GTOs permit analytical evaluation of the
standard molecular one-electron integrals: the overlap integral of two s-type GTOs (centers $A$, $B$,
exponents $\alpha>0$, $\beta>0$) has the closed form
$\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$.
-/
theorem gto_overlap_integral_closed_form (α β A B : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, gauss1D α (x - A) * gauss1D β (x - B) =
      Real.sqrt (Real.pi / (α + β)) * Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) :=
  gauss1D_overlap_integral α β A B hα hβ

/--
【中文】Gaussian 乘积定理（解析可积性的代数基础）：两个一维 Gaussian 原初的乘积仍是 Gaussian。

[English] Gaussian product theorem (the algebraic basis of analytic integrability): the product of two
one-dimensional Gaussian primitives is again a Gaussian.
-/
theorem gaussian_product_theorem (α β A B x : ℝ) (h : α + β ≠ 0) :
    gauss1D α (x - A) * gauss1D β (x - B) =
      Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) *
        gauss1D (α + β) (x - (α * A + β * B) / (α + β)) :=
  gauss1D_product_eq α β A B x h

/-! ## Molecular orbitals expanded in a finite atom-centered basis -/

/--
【中文】卡片“分子轨道按以原子为中心的有限基组展开”：展开 $\psi=\sum_i c_i\chi_i$ 关于系数可加。

[English] The card's "molecular orbitals are expanded in finite basis sets of atom-centered functions":
the expansion $\psi=\sum_i c_i\chi_i$ is additive in the coefficients.
-/
theorem mo_expansion_add {n : ℕ} (B : AtomCenteredBasis n) (c c' : Fin n → ℝ) :
    expandMO B (c + c') = fun r => expandMO B c r + expandMO B c' r :=
  expandMO_add B c c'

/--
【中文】展开关于系数齐次。

[English] The expansion is homogeneous in the coefficients.
-/
theorem mo_expansion_const_mul {n : ℕ} (B : AtomCenteredBasis n) (a : ℝ) (c : Fin n → ℝ) :
    expandMO B (fun i => a * c i) = fun r => a * expandMO B c r :=
  expandMO_const_mul B a c

/--
【中文】若有限基组的基函数线性无关（显式假设 `h`），则分子轨道展开的系数由分子轨道唯一确定。

[English] If the functions of the finite basis set are linearly independent (the explicit hypothesis
`h`), then the expansion coefficients are uniquely determined by the molecular orbital.
-/
theorem mo_expansion_coefficients_unique {n : ℕ} (B : AtomCenteredBasis n)
    (h : LinearIndependent ℝ (fun i => (B.funcs i).eval)) :
    Function.Injective (expandMO B) :=
  expandMO_injective B h

/--
【中文】以原子核 `A` 为中心的 s 型 GTO 等于其径向因子在电子–核距离处的取值乘以归一化常数：把
`gtoRadial` 上的定理与以原子为中心的笛卡尔 GTO 联系起来。

[English] An s-type GTO centered on the nucleus `A` equals its radial factor evaluated at the
electron–nucleus distance, times the normalization constant: this connects the theorems on
`gtoRadial` with the atom-centered Cartesian GTO.
-/
theorem atom_centered_s_gto_radial (A : Vec3) (N α : ℝ) (r : Vec3) :
    gtoCentered A N α 0 0 0 r = N * gtoRadial α (dist3 A r) :=
  gtoCentered_s_eq_radial A N α r

/-! ## The named contraction schemes -/

/--
【中文】卡片点名的收缩方案的原初与函数计数：STO-3G 每个 STO 用 3 个 GTO；6-31G 内层 1 个 6-GTO 收缩
函数，价层 3+1 两个收缩函数。

[English] Primitive and function counts of the contraction schemes named by the card: STO-3G fits each
STO with 3 GTOs; 6-31G has one 6-GTO contracted core function and the two 3+1 contracted valence
functions.
-/
theorem named_basis_contraction_counts :
    sto3GShell.totalPrimitives = 3 ∧ sto3GShell.nFunctions = 1 ∧
      g631.core.totalPrimitives = 6 ∧ g631.core.nFunctions = 1 ∧
      g631.valence.totalPrimitives = 4 ∧ g631.valence.nFunctions = 2 :=
  ⟨sto3GShell_counts.1, sto3GShell_counts.2, g631_core_counts.1, g631_core_counts.2,
    g631_valence_counts.1, g631_valence_counts.2⟩

/--
【中文】卡片的加极化关系：6-31G ⊂ 6-31G* ⊂ 6-31G** 成立且严格（反向不成立），并且加极化保持内层与
价层收缩方案不变。

[English] The card's polarization-augmentation relation: 6-31G ⊂ 6-31G* ⊂ 6-31G** holds and is strict
(the converse fails), and polarization augmentation keeps the core and valence contraction schemes.
-/
theorem split_valence_polarization_chain :
    Polarizes g631 g631Star ∧ Polarizes g631Star g631StarStar ∧
      ¬ Polarizes g631Star g631 ∧ ¬ Polarizes g631StarStar g631Star ∧
      g631StarStar.totalPrimitives = g631.totalPrimitives :=
  ⟨g631_polarizes_g631Star, g631Star_polarizes_g631StarStar,
    not_g631Star_polarizes_g631, not_g631StarStar_polarizes_g631Star,
    g631StarStar_keeps_g631_contractions⟩

/--
【中文】卡片“6-31G*（重原子加d函数）或6-31G**（H再加p函数）”：6-31G* 的极化函数全部在重原子上，
6-31G** 另有加在氢原子上的极化函数；角动量分别为 `l = 2`（d）与 `l = 1`（p）。

[English] The card's "6-31G* (d functions on heavy atoms) or 6-31G** (also p functions on H)": all
polarization functions of 6-31G* are on heavy atoms, while 6-31G** additionally has a polarization
function on hydrogen; their angular momenta are `l = 2` (d) and `l = 1` (p).
-/
theorem polarization_targets_and_angular_momenta :
    (∀ f ∈ g631Star.polarization, f.onHydrogen = false) ∧
      (∃ f ∈ g631StarStar.polarization, f.onHydrogen = true) ∧
      dOnHeavy.l = 2 ∧ pOnHydrogen.l = 1 :=
  ⟨g631Star_no_hydrogen_polarization, g631StarStar_has_hydrogen_polarization,
    polarization_angular_momenta.1, polarization_angular_momenta.2.1⟩

end BASIS
