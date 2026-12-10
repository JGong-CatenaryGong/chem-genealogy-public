/-
  Wegscheider Cycle Conditions for Detailed Balance (TH-000128)
  — algebraic proofs / 代数证明模块.

  【中文】本模块证明与具体网络无关的代数恒等式：
  * 正数的有限整数幂之积等于指数和的幂；
  * 产物单体项分解为反应物单体项与净单体项之积；
  * 正浓度的反应物单体项为正，平衡常数比为正；
  * 细致平衡的通量形式与净形式 `∏ c_i^{ν_{ir}} = K_r` 等价；
  * 正数上的对数-乘积等价：`∑ λ_r log K_r = 0 ↔ ∏ K_r^{λ_r} = 1`。

  【English】This module proves algebraic identities independent of any
  concrete network:
  * a finite product of integer powers of a positive number equals the
    power of the exponent sum;
  * the product monomial factors into the reactant monomial times the net
    monomial;
  * reactant monomials at positive concentrations and equilibrium-constant
    ratios are positive;
  * the flux form of detailed balance is equivalent to the net form
    `∏ c_i^{ν_{ir}} = K_r`;
  * the logarithm-product equivalence for positive numbers,
    `∑ λ_r log K_r = 0 ↔ ∏ K_r^{λ_r} = 1`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators
open ChemLean.Kernel

namespace WEG

/-- 【中文】若 `a ≠ 0`，则 `∏_i a^{n_i} = a^{∑_i n_i}`（整数指数）。

[English] If `a ≠ 0`, then `∏_i a^{n_i} = a^{∑_i n_i}` for integer
exponents. -/
lemma prod_zpow_eq_zpow_sum {ι : Type*} [Fintype ι] (a : ℝ) (ha : a ≠ 0)
    (n : ι → ℤ) : ∏ i, a ^ n i = a ^ (∑ i, n i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← zpow_add₀ ha]

namespace ReversibleNetwork

variable {Species R : Type*} [Fintype Species] [Fintype R]

/-- 【中文】净化学计量记录与 kernel 的 `ReactionStoichiometry.coeff` 逐项
一致。

[English] The recorded net stoichiometry agrees term by term with the
kernel's `ReactionStoichiometry.coeff`. -/
theorem netStoichiometry_coeff (N : ReversibleNetwork Species R) (r : R)
    (i : Species) : (N.netStoichiometry r).coeff i = (N.netCoeff r i : ℝ) := rfl

/-- 【中文】平衡常数比与 kernel 的 `PreEquilibriumApprox.K_eq` 一致；这里只
复用一个正逆速率对的代数比值，不假设预平衡近似。

[English] The equilibrium-constant ratio agrees with the kernel's
`PreEquilibriumApprox.K_eq`; this only reuses the algebraic ratio of a
forward/reverse rate pair and does not assume a pre-equilibrium
approximation. -/
theorem equilibriumConstant_eq_preEquilibrium_K_eq
    (N : ReversibleNetwork Species R) (r : R) :
    N.equilibriumConstant r =
      (PreEquilibriumApprox.mk (N.kForward r) (N.kReverse r)
        (N.kForward_pos r) (N.kReverse_pos r)).K_eq := rfl

/-- 【中文】产物单体项等于反应物单体项乘以净单体项：
`∏_i c_i^{β_{ir}} = (∏_i c_i^{α_{ir}}) (∏_i c_i^{ν_{ir}})`，
在 `c_i > 0` 时成立。

[English] The product monomial equals the reactant monomial times the net
monomial, `∏_i c_i^{β_{ir}} = (∏_i c_i^{α_{ir}}) (∏_i c_i^{ν_{ir}})`,
for `c_i > 0`. -/
lemma productMonomial_eq_reactant_mul_net (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) (r : R) :
    N.productMonomial c r = N.reactantMonomial c r * N.netMonomial c r := by
  unfold productMonomial reactantMonomial netMonomial monomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  have hci : c i ≠ 0 := ne_of_gt (hc i)
  have h : ((N.beta r i : ℤ)) = ((N.alpha r i : ℤ)) + N.netCoeff r i := by
    unfold netCoeff
    ring
  rw [h, zpow_add₀ hci]

/-- 【中文】在正浓度下，反应物单体项严格为正。

[English] At positive concentrations, every reactant monomial is strictly
positive. -/
lemma reactantMonomial_pos (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) (r : R) :
    0 < N.reactantMonomial c r := by
  unfold reactantMonomial monomial
  exact Finset.prod_pos fun i _ => zpow_pos (hc i) _

/-- 【中文】平衡常数比 `K_r = k⁺_r / k⁻_r` 严格为正。

[English] The equilibrium-constant ratio `K_r = k⁺_r / k⁻_r` is strictly
positive. -/
lemma equilibriumConstant_pos (N : ReversibleNetwork Species R) (r : R) :
    0 < N.equilibriumConstant r :=
  div_pos (N.kForward_pos r) (N.kReverse_pos r)

/-- 【中文】在正浓度 `c` 下，细致平衡的通量形式等价于净形式
`∀ r, ∏_i c_i^{ν_{ir}} = K_r`。

[English] At a positive concentration `c`, the flux form of detailed
balance is equivalent to the net form
`∀ r, ∏_i c_i^{ν_{ir}} = K_r`. -/
theorem detailedBalance_iff_net (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) :
    N.DetailedBalance c ↔ N.NetDetailedBalance c := by
  constructor
  · intro hdb r
    have hdb_r := hdb r
    rw [N.productMonomial_eq_reactant_mul_net c hc r] at hdb_r
    have hMα : N.reactantMonomial c r ≠ 0 := ne_of_gt (N.reactantMonomial_pos c hc r)
    have hkm : N.kReverse r ≠ 0 := ne_of_gt (N.kReverse_pos r)
    have h1 : N.kForward r * N.reactantMonomial c r =
        (N.kReverse r * N.netMonomial c r) * N.reactantMonomial c r := by
      rw [hdb_r]
      ring
    have h2 : N.kForward r = N.kReverse r * N.netMonomial c r :=
      mul_right_cancel₀ hMα h1
    unfold equilibriumConstant
    rw [eq_div_iff hkm]
    rw [h2]
    ring
  · intro hnet r
    rw [N.productMonomial_eq_reactant_mul_net c hc r, hnet r]
    unfold equilibriumConstant
    have hkm : N.kReverse r ≠ 0 := ne_of_gt (N.kReverse_pos r)
    field_simp [hkm]

/-- 【中文】对任意正数族 `K_r > 0` 与整数系数 `λ_r`，
`∑_r λ_r log K_r = 0` 当且仅当 `∏_r K_r^{λ_r} = 1`。

[English] For any family of positive numbers `K_r > 0` and integer
coefficients `λ_r`, `∑_r λ_r log K_r = 0` if and only if
`∏_r K_r^{λ_r} = 1`. -/
theorem log_sum_eq_zero_iff_prod_zpow_eq_one
    (K : R → ℝ) (hK : ∀ r, 0 < K r) (lam : R → ℤ) :
    (∑ r, (lam r : ℝ) * Real.log (K r) = 0) ↔
      (∏ r, K r ^ (lam r) = 1) := by
  constructor
  · intro hlog
    have hprodpos : 0 < ∏ r, K r ^ (lam r) :=
      Finset.prod_pos fun r _ => zpow_pos (hK r) _
    have hlogprod : Real.log (∏ r, K r ^ (lam r)) = 0 := by
      rw [Real.log_prod (fun r _ => zpow_ne_zero _ (ne_of_gt (hK r)))]
      rw [Finset.sum_congr rfl (fun r _ => Real.log_zpow (K r) (lam r))]
      simpa [mul_comm] using hlog
    rcases Real.log_eq_zero.mp hlogprod with h0 | h1 | hneg
    · exact absurd h0 (ne_of_gt hprodpos)
    · exact h1
    · linarith
  · intro hprod
    have hlogprod : Real.log (∏ r, K r ^ (lam r)) = 0 := by
      rw [hprod, Real.log_one]
    rw [Real.log_prod (fun r _ => zpow_ne_zero _ (ne_of_gt (hK r)))] at hlogprod
    rw [Finset.sum_congr rfl (fun r _ => Real.log_zpow (K r) (lam r))] at hlogprod
    simpa [mul_comm] using hlogprod

end ReversibleNetwork

end WEG
