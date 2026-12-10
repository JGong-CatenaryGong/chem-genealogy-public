/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — finite-sum summation lemmas / 有限求和引理.

  【中文】本文件收集 MP2 形式化所需的有限和代数引理：
  * `two_mul_sum_lt`：对对称核（对角为零），先按 `x < y` 求有序对之和再乘 2，
    等于全有序对之和；
  * `sum4_eq_sum_product`：四重嵌套和改写为四元组乘积集上的单重和；
  * `two_mul_outer`：把逐点等式 `2 * g = h` 提升到嵌套和。

  【English】This file collects the finite-sum lemmas needed by the MP2
  formalization:
  * `two_mul_sum_lt`: for a symmetric kernel with vanishing diagonal, twice
    the sum over ordered pairs `x < y` equals the full ordered sum;
  * `sum4_eq_sum_product`: rewrites a fourfold nested sum as a single sum
    over a product set of quadruples;
  * `two_mul_outer`: lifts a pointwise identity `2 * g = h` to nested sums.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions

open Finset
open scoped BigOperators

namespace MP2

variable {α : Type*}

/-- 【中文】设 `f` 关于两个指标对称且对角为零。把 `s` 上的有序对分成
`x < y`、`x = y`、`y < x` 三类；对角项为零，两类非对角项相等，因此
`2 * ∑_{x<y} f x y = ∑_{x,y} f x y`。

[English] Suppose `f` is symmetric in its two indices and vanishes on the
diagonal. Splitting the ordered pairs over `s` into `x < y`, `x = y` and
`y < x`, the diagonal contributes zero and the two off-diagonal classes are
equal, hence `2 * ∑_{x<y} f x y = ∑_{x,y} f x y`. -/
theorem two_mul_sum_lt [DecidableEq α] [LinearOrder α]
    (s : Finset α) (f : α → α → ℝ)
    (hsymm : ∀ x y, f x y = f y x) (hdiag : ∀ x, f x x = 0) :
    2 * (∑ x ∈ s, ∑ y ∈ s, if x < y then f x y else 0)
      = ∑ x ∈ s, ∑ y ∈ s, f x y := by
  have hswap : (∑ x ∈ s, ∑ y ∈ s, if y < x then f y x else 0)
      = ∑ x ∈ s, ∑ y ∈ s, if x < y then f x y else 0 := by
    rw [Finset.sum_comm]
  calc
    2 * (∑ x ∈ s, ∑ y ∈ s, if x < y then f x y else 0)
        = (∑ x ∈ s, ∑ y ∈ s, if x < y then f x y else 0)
          + (∑ x ∈ s, ∑ y ∈ s, if x < y then f x y else 0) := by ring
    _ = (∑ x ∈ s, ∑ y ∈ s, if x < y then f x y else 0)
          + (∑ x ∈ s, ∑ y ∈ s, if y < x then f y x else 0) := by rw [hswap]
    _ = ∑ x ∈ s, ∑ y ∈ s,
          ((if x < y then f x y else 0) + (if y < x then f y x else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_add_distrib]
    _ = ∑ x ∈ s, ∑ y ∈ s, f x y := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases hxy : x < y
        · have hyx : ¬ y < x := not_lt_of_gt hxy
          simp [hxy, hyx]
        · by_cases hyx : y < x
          · simp [hxy, hyx, hsymm y x]
          · have hEq : x = y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
            subst hEq
            simp [hdiag]

/-- 【中文】把四重嵌套有限和改写为四元组乘积集
`((s ×ˢ t) ×ˢ (u ×ˢ v))` 上的单重和，便于使用 `Finset.sum_subset` 做分块。

[English] Rewrites a fourfold nested finite sum as a single sum over the
product set of quadruples `((s ×ˢ t) ×ˢ (u ×ˢ v))`, which makes block
decompositions via `Finset.sum_subset` straightforward. -/
theorem sum4_eq_sum_product {ι : Type*} [DecidableEq ι]
    (s t u v : Finset ι) (F : ι → ι → ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ a ∈ u, ∑ b ∈ v, F i j a b)
      = ∑ q ∈ ((s ×ˢ t) ×ˢ (u ×ˢ v)), F q.1.1 q.1.2 q.2.1 q.2.2 := by
  rw [Finset.sum_product (f := fun q : (ι × ι) × (ι × ι) => F q.1.1 q.1.2 q.2.1 q.2.2)]
  simp_rw [Finset.sum_product]

/-- 【中文】若对每个指标都有 `2 * g i j = h i j`，则对任意有限集
`2 * ∑_{i∈s}∑_{j∈t} g i j = ∑_{i∈s}∑_{j∈t} h i j`。

[English] If `2 * g i j = h i j` holds pointwise, then
`2 * ∑_{i∈s}∑_{j∈t} g i j = ∑_{i∈s}∑_{j∈t} h i j` for any finite sets. -/
theorem two_mul_outer {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (g h : ι → κ → ℝ)
    (hgh : ∀ i j, 2 * g i j = h i j) :
    2 * (∑ i ∈ s, ∑ j ∈ t, g i j) = ∑ i ∈ s, ∑ j ∈ t, h i j := by
  simp_rw [← hgh]
  simp_rw [Finset.mul_sum]

end MP2
