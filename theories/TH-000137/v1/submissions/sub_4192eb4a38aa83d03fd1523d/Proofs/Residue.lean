import Definitions
import Proofs.Algebra

/-!
# The Bateman residue sum solves the decay-chain balance equations

理论卡 TH-000137 的留数求和给出各核素的数量轨迹。本模块证明：对互异的衰变常数，留数
求和 `residueSum` 满足链式平衡方程
`Ṅ_1 = -λ_1 N_1`、`Ṅ_i = λ_{i-1} N_{i-1} - λ_i N_i`，且初值只有母核素非零。
关键结构事实是留数求和的一个“插入恒等式”：向节点集加入新节点 `i` 时
`(d/dt) residueSum(insert i s) + λ_i · residueSum(insert i s) = residueSum s`，
其证明只需分母的乘积分解，不需要偏分式恒等式；偏分式恒等式只用于初值条件。

For distinct decay constants the residue sum `residueSum` satisfies the chain balance
equations, and its initial data is concentrated on the parent. The structural fact is an
insertion identity: adding a node `i` to the node set gives
`(d/dt) residueSum(insert i s) + λ_i · residueSum(insert i s) = residueSum s`.
It only needs the product decomposition of the denominators; the partial-fraction
identity is used solely for the initial condition, where the alternating sum vanishes.
-/

namespace Bateman

open scoped BigOperators
open Polynomial Finset

noncomputable section

/-- Derivative of the exponential factor `t ↦ e^{-λ_k t}`.
指数因子 `t ↦ e^{-λ_k t}` 的导数。 -/
lemma hasDerivAt_exp_neg_mul (lam : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(lam k) * s))
      (-(lam k) * Real.exp (-(lam k) * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(lam k) * s) (-(lam k)) t := by
    simpa using hasDerivAt_const_mul (-(lam k)) (x := t)
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (-(lam k) * s))
      ((-(lam k)) • NormedSpace.exp (-(lam k) * t)) t :=
    HasDerivAt.scomp (x := t) (hasDerivAt_exp (x := -(lam k) * t)) h1
  rw [Real.exp_eq_exp_ℝ]
  convert h2 using 1

/-- Derivative of the whole residue sum over a node set.
节点集上留数求和的导数。 -/
lemma hasDerivAt_residueSum (lam : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) :
    HasDerivAt (fun u => residueSum lam s u)
      (∑ k ∈ s, (-(lam k)) * Real.exp (-(lam k) * t) * (batemanDenom lam s k)⁻¹) t := by
  have h : ∀ k ∈ s, HasDerivAt
      (fun u : ℝ => Real.exp (-(lam k) * u) * (batemanDenom lam s k)⁻¹)
      ((-(lam k)) * Real.exp (-(lam k) * t) * (batemanDenom lam s k)⁻¹) t := by
    intro k _
    have hk := (hasDerivAt_exp_neg_mul lam k t).mul_const ((batemanDenom lam s k)⁻¹)
    convert hk using 1
  have hs := HasDerivAt.sum (u := s)
    (A := fun k u => Real.exp (-(lam k) * u) * (batemanDenom lam s k)⁻¹)
    (A' := fun k => (-(lam k)) * Real.exp (-(lam k) * t) * (batemanDenom lam s k)⁻¹) h
  have hfun : (fun u => residueSum lam s u)
      = fun u => ∑ k ∈ s, Real.exp (-(lam k) * u) * (batemanDenom lam s k)⁻¹ := by
    funext u
    rw [residueSum]
  rw [hfun]
  simpa only [Finset.sum_fn] using hs

/-- The alternating sum vanishes at `t = 0` when the node set has at least two distinct nodes.
This is the card's claim that the alternating sum vanishes at `t = 0` for `n > 1`.
节点数至少为 2 且互异时，留数求和 `t = 0` 处的交错和为零。 -/
lemma residueSum_zero_of_nodup (lam : ℕ → ℝ) (s : Finset ℕ) (hcard : 2 ≤ s.card)
    (hv : ∀ a ∈ s, ∀ b ∈ s, lam a = lam b → a = b) :
    residueSum lam s 0 = 0 := by
  have h : residueSum lam s 0 = ∑ k ∈ s, (batemanDenom lam s k)⁻¹ := by
    rw [residueSum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [mul_zero, Real.exp_zero, one_mul]
  rw [h]
  exact sum_inv_prod_zero s lam hcard hv

/-- Insertion identity: adding a node `i ∉ s` multiplies the residue sum by the
integrating factor of `λ_i`; equivalently the derivative of the enlarged sum plus
`λ_i` times the enlarged sum is the smaller residue sum.
插入恒等式：向节点集加入新节点 `i` 时，扩大后的留数求和的导数加 `λ_i` 倍等于原来的留数求和。 -/
lemma residueSum_insert_add (lam : ℕ → ℝ) (s : Finset ℕ) (i : ℕ) (hi : i ∉ s)
    (hdist : ∀ a ∈ insert i s, ∀ b ∈ insert i s, lam a = lam b → a = b) (t : ℝ) :
    (∑ k ∈ insert i s,
        (-(lam k)) * Real.exp (-(lam k) * t) * (batemanDenom lam (insert i s) k)⁻¹)
      + lam i * residueSum lam (insert i s) t = residueSum lam s t := by
  have hdist' : ∀ k ∈ s, lam i ≠ lam k := by
    intro k hk hik
    have hki : k = i := hdist k (mem_insert_of_mem hk) i (mem_insert_self i s) hik.symm
    exact hi (hki ▸ hk)
  have hcombine : (∑ k ∈ insert i s,
        (-(lam k)) * Real.exp (-(lam k) * t) * (batemanDenom lam (insert i s) k)⁻¹)
      + lam i * (∑ k ∈ insert i s,
        Real.exp (-(lam k) * t) * (batemanDenom lam (insert i s) k)⁻¹)
      = ∑ k ∈ insert i s,
        (lam i - lam k) * Real.exp (-(lam k) * t) *
          (batemanDenom lam (insert i s) k)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have herase : ∀ k ∈ s, (insert i s).erase k = insert i (s.erase k) := by
    intro k hk
    exact erase_insert_of_ne (by rintro rfl; exact hi hk)
  have hstep : ∑ k ∈ insert i s,
        (lam i - lam k) * Real.exp (-(lam k) * t) *
          (batemanDenom lam (insert i s) k)⁻¹
      = ∑ k ∈ s, Real.exp (-(lam k) * t) * (batemanDenom lam s k)⁻¹ := by
    rw [sum_insert hi]
    have hzero : (lam i - lam i) * Real.exp (-(lam i) * t) *
        (batemanDenom lam (insert i s) i)⁻¹ = 0 := by ring
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [batemanDenom, batemanDenom, herase k hk, prod_insert (by simp [hi])]
    have hne : (lam i - lam k) ≠ 0 := sub_ne_zero.mpr (hdist' k hk)
    field_simp [hne]
  simp only [residueSum]
  rw [hcombine, hstep]

/-- The residue sum of the first species is the simple exponential decay of the parent.
第一个核素的留数求和就是母核素的简单指数衰减。 -/
lemma residueSum_nodeSet_zero (lam : ℕ → ℝ) (t : ℝ) :
    residueSum lam (nodeSet 0) t = Real.exp (-(lam 0) * t) := by
  rw [residueSum, nodeSet, Finset.range_one, Finset.sum_singleton]
  simp [batemanDenom]

/-- The product of ancestors is `1` for the first species (empty product convention).
第一个核素的祖先乘积为 `1`（空积约定）。 -/
lemma rateProduct_zero (lam : ℕ → ℝ) : rateProduct lam 0 = 1 := by
  simp [rateProduct]

/-- A one-step recursion for the ancestor product.
祖先乘积的一步递推。 -/
lemma rateProduct_succ (lam : ℕ → ℝ) (i : ℕ) :
    rateProduct lam (i + 1) = lam i * rateProduct lam i := by
  rw [rateProduct, Finset.prod_range_succ, mul_comm, rateProduct]

/-- Abundance of the first species.
第一个核素的数量轨迹。 -/
lemma abundance_zero (lam : ℕ → ℝ) (N0 : ℝ) (t : ℝ) :
    abundance lam N0 0 t = N0 * Real.exp (-(lam 0) * t) := by
  rw [abundance, rateProduct_zero, residueSum_nodeSet_zero]
  ring

/-- The first species starts at the parent abundance (empty product convention).
第一个核素的初值等于母核素数量。 -/
lemma abundance_initial_zero (lam : ℕ → ℝ) (N0 : ℝ) :
    abundance lam N0 0 0 = N0 := by
  rw [abundance_zero, mul_zero, Real.exp_zero, mul_one]

/-- Every other species starts at zero, which is the card's initial condition `N_i(0) = 0`
for `i ≥ 2`.
其余核素初值为零，即卡片中 `i ≥ 2` 时 `N_i(0) = 0`。 -/
lemma abundance_initial_succ (lam : ℕ → ℝ) (N0 : ℝ) (i : ℕ)
    (hdist : ∀ a ∈ nodeSet (i + 1), ∀ b ∈ nodeSet (i + 1), lam a = lam b → a = b) :
    abundance lam N0 (i + 1) 0 = 0 := by
  rw [abundance, nodeSet]
  have hcard : 2 ≤ (Finset.range (i + 1 + 1)).card := by
    rw [Finset.card_range]
    omega
  have hv : ∀ a ∈ Finset.range (i + 1 + 1), ∀ b ∈ Finset.range (i + 1 + 1),
      lam a = lam b → a = b := by
    intro a ha b hb hab
    exact hdist a (by simpa [nodeSet] using ha) b (by simpa [nodeSet] using hb) hab
  rw [residueSum_zero_of_nodup lam _ hcard hv, mul_zero]

/-- The chain balance equation for the first species: `Ṅ_1 = -λ_1 N_1`.
第一个核素的链式平衡方程 `Ṅ_1 = -λ_1 N_1`。 -/
theorem abundance_hasDerivAt_zero (lam : ℕ → ℝ) (N0 : ℝ) (t : ℝ) :
    HasDerivAt (fun u => abundance lam N0 0 u) (-(lam 0) * abundance lam N0 0 t) t := by
  have h := hasDerivAt_exp_neg_mul lam 0 t
  have hm : HasDerivAt (fun u : ℝ => N0 * Real.exp (-(lam 0) * u))
      (N0 * (-(lam 0) * Real.exp (-(lam 0) * t))) t := h.const_mul N0
  have hab : (fun u : ℝ => abundance lam N0 0 u)
      = fun u : ℝ => N0 * Real.exp (-(lam 0) * u) := by
    funext u
    exact abundance_zero lam N0 u
  rw [hab]
  convert hm using 1
  rw [abundance_zero]
  ring

/-- The chain balance equation for species `i+2`:
`Ṅ_{i+2} = λ_{i+1} N_{i+1} - λ_{i+2} N_{i+2}`.
第 `i+2` 个核素的链式平衡方程。 -/
theorem abundance_hasDerivAt_succ (lam : ℕ → ℝ) (N0 : ℝ) (i : ℕ)
    (hdist : ∀ a ∈ nodeSet (i + 1), ∀ b ∈ nodeSet (i + 1), lam a = lam b → a = b)
    (t : ℝ) :
    HasDerivAt (fun u => abundance lam N0 (i + 1) u)
      (lam i * abundance lam N0 i t - lam (i + 1) * abundance lam N0 (i + 1) t) t := by
  have hins : nodeSet (i + 1) = insert (i + 1) (nodeSet i) := by
    rw [nodeSet, nodeSet]
    exact Finset.range_add_one
  have hni : i + 1 ∉ nodeSet i := by
    rw [nodeSet]
    simp
  have hdist' : ∀ a ∈ insert (i + 1) (nodeSet i), ∀ b ∈ insert (i + 1) (nodeSet i),
      lam a = lam b → a = b := by
    rw [← hins]
    exact hdist
  have hderiv := hasDerivAt_residueSum lam (nodeSet (i + 1)) t
  have hinsid := residueSum_insert_add lam (nodeSet i) (i + 1) hni hdist' t
  have hinsid' : (∑ k ∈ nodeSet (i + 1), (-(lam k)) * Real.exp (-(lam k) * t) *
        (batemanDenom lam (nodeSet (i + 1)) k)⁻¹)
      + lam (i + 1) * residueSum lam (nodeSet (i + 1)) t = residueSum lam (nodeSet i) t := by
    rw [hins]
    exact hinsid
  have hsum : (∑ k ∈ nodeSet (i + 1), (-(lam k)) * Real.exp (-(lam k) * t) *
        (batemanDenom lam (nodeSet (i + 1)) k)⁻¹)
      = residueSum lam (nodeSet i) t - lam (i + 1) * residueSum lam (nodeSet (i + 1)) t := by
    linarith [hinsid']
  have hA : HasDerivAt (fun u => residueSum lam (nodeSet (i + 1)) u)
      (residueSum lam (nodeSet i) t -
        lam (i + 1) * residueSum lam (nodeSet (i + 1)) t) t := by
    rw [← hsum]
    exact hderiv
  have hmul := hA.const_mul (N0 * rateProduct lam (i + 1))
  have hab : (fun u => abundance lam N0 (i + 1) u)
      = fun u => (N0 * rateProduct lam (i + 1)) * residueSum lam (nodeSet (i + 1)) u := by
    funext u
    rw [abundance]
  refine HasDerivAt.congr_deriv hmul ?_
  rw [abundance, abundance, rateProduct_succ]
  ring

end

end Bateman
