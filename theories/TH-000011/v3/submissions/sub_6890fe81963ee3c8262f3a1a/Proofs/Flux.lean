/-
  Reactive-flux theory (TH-000011), proofs.

  Everything here is elementary rational arithmetic on finite velocity lists.
  The content is the card's counterexample: on the symmetric pair `[v, -v]`
  with `v > 0` the signed total flux vanishes while the one-sided positive
  flux equals `v`, so the two functionals are not related by the factor `2`.

  反应流理论（TH-000011）证明文件。

  以下全部是有限速度列表上的初等有理数算术。内容即理论卡的反例：在 `v > 0` 的
  对称对 `[v, -v]` 上，带符号总通量为零，而单向正通量等于 `v`，因此两个泛函
  之间不存在因子 `2` 的关系。
-/
import Definitions
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ReactiveFlux

/-! ## Pointwise reductions on the symmetric pair -/

/-- On any symmetric pair `[v, -v]` the signed total flux cancels exactly.

在任何对称对 `[v, -v]` 上，带符号总通量精确抵消为零。 -/
theorem signedFlux_symmetricPair (v : ℚ) : signedFlux (symmetricPair v) = 0 := by
  simp [signedFlux, symmetricPair, fluxContribution]

/-- For positive `v` the one-sided positive flux of `[v, -v]` is exactly `v`:
the member `-v` is discarded by the positivity filter.

对正的 `v`，`[v, -v]` 的单向正通量恰为 `v`：成员 `-v` 被正性过滤丢弃。 -/
theorem oneSidedFlux_symmetricPair {v : ℚ} (hv : 0 < v) :
    oneSidedFlux (symmetricPair v) = v := by
  have hneg : ¬ (0 < -v) := by linarith
  simp [oneSidedFlux, symmetricPair, fluxContribution, hv, hneg]

/-- The doubled one-sided flux of the symmetric pair is `2 * v`.

对称对的单向通量两倍等于 `2 * v`。 -/
theorem two_mul_oneSidedFlux_symmetricPair {v : ℚ} (hv : 0 < v) :
    2 * oneSidedFlux (symmetricPair v) = 2 * v := by
  rw [oneSidedFlux_symmetricPair hv]

/-! ## The counterexample and its universal form -/

/-- Counterexample to the disputed identity: for every positive rational
velocity `v` the symmetric pair `[v, -v]` satisfies
`signedFlux ≠ 2 * oneSidedFlux`.  The left side is `0`, the right side is
`2 * v > 0`.

对被质疑恒等式的反例：对任意正有理速度 `v`，对称对 `[v, -v]` 满足
`signedFlux ≠ 2 * oneSidedFlux`。左边为 `0`，右边为 `2 * v > 0`。 -/
theorem signedFlux_ne_two_mul_oneSidedFlux_of_pos (v : ℚ) (hv : 0 < v) :
    signedFlux (symmetricPair v) ≠ 2 * oneSidedFlux (symmetricPair v) := by
  rw [signedFlux_symmetricPair, oneSidedFlux_symmetricPair hv]
  intro h
  linarith

/-- The general identity fails: it is not the case that every velocity sample
satisfies `signedFlux = 2 * oneSidedFlux`.  The witness is the pair `[1, -1]`.

一般恒等式不成立：并非每个速度样本都满足 `signedFlux = 2 * oneSidedFlux`。
见证是速度对 `[1, -1]`。 -/
theorem not_forall_fluxIdentity : ¬ ∀ vs : VelocitySample, FluxIdentity vs := by
  intro h
  have h1 : FluxIdentity (symmetricPair 1) := h (symmetricPair 1)
  have h2 : signedFlux (symmetricPair 1) ≠ 2 * oneSidedFlux (symmetricPair 1) :=
    signedFlux_ne_two_mul_oneSidedFlux_of_pos 1 (by norm_num)
  exact h2 h1

/-- The predicate is not vacuous: the empty sample satisfies the disputed
identity (`0 = 2 * 0`), so `not_forall_fluxIdentity` is a genuine failure of
the general claim rather than an unsatisfiable hypothesis.

该谓词并非空洞：空样本满足被质疑的恒等式（`0 = 2 * 0`），因此
`not_forall_fluxIdentity` 是一般断言的真实失败，而不是不可满足的假设。 -/
theorem exists_fluxIdentity : ∃ vs : VelocitySample, FluxIdentity vs := by
  refine ⟨[], ?_⟩
  simp [FluxIdentity, signedFlux, oneSidedFlux]

/-! ## Elementary structural facts -/

/-- The one-sided positive flux is always nonnegative: it sums only strictly
positive contributions.

单向正通量总是非负的：它只对严格正的贡献求和。 -/
theorem oneSidedFlux_nonneg (vs : VelocitySample) : 0 ≤ oneSidedFlux vs := by
  unfold oneSidedFlux
  refine List.sum_nonneg ?_
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hydec : decide (0 < y) = true := (List.mem_filter.mp hy).2
  have hypos : 0 < y := of_decide_eq_true hydec
  simpa [fluxContribution] using le_of_lt hypos

/-- A sample with no positive velocity has zero one-sided positive flux.

不含正速度的样本，其单向正通量为零。 -/
theorem oneSidedFlux_eq_zero_of_forall_nonpos (vs : VelocitySample)
    (h : ∀ v ∈ vs, v ≤ 0) : oneSidedFlux vs = 0 := by
  unfold oneSidedFlux
  have hnil : vs.filter (fun v => decide (0 < v)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have hpos : 0 < v := of_decide_eq_true (List.mem_filter.mp hv).2
    exact absurd hpos (not_lt.mpr (h v (List.mem_filter.mp hv).1))
  rw [hnil]
  simp

/-- Concrete non-definitional values at `v = 3`: the signed flux is `0` and the
one-sided flux is `3`.

`v = 3` 处的具体非定义展开数值：带符号通量为 `0`，单向通量为 `3`。 -/
theorem concretePairValues :
    signedFlux (symmetricPair 3) = 0 ∧ oneSidedFlux (symmetricPair 3) = 3 := by
  constructor
  · norm_num [signedFlux, symmetricPair, fluxContribution]
  · norm_num [oneSidedFlux, symmetricPair, fluxContribution]

end ReactiveFlux
