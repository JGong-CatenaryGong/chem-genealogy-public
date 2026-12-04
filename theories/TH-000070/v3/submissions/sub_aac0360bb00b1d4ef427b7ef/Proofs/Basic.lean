/-
  Algebraic core of the cubic correlation-energy extrapolation (TH-000070).

  The proof shows that the inverse-cubic two-point model uniquely determines the
  parameter `Einf`, and that the displayed rational formula computes it.  The
  only analytic input is the positivity of the cardinal difference
  `n^3 - (n-1)^3` for `n ≥ 2`; all remaining steps are field algebra.

  三次反幂相关能外推的代数核心（TH-000070）。

  证明表明：三次反幂两点模型唯一确定参数 `Einf`，且给出的有理公式确实计算它。
  唯一需要分析的地方是 `n ≥ 2` 时基数差 `n^3 - (n-1)^3` 的正性；其余步骤都是
  域代数。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CORRCBS

open ChemLean.Kernel

noncomputable section

/-- Casting `n - 1` to a real number, for `n ≥ 1`, is the real predecessor
`n - 1`.

  `n ≥ 1` 时，把自然数 `n - 1` 强转为实数等于实数前驱 `n - 1`。 -/
lemma cast_pred (n : ℕ) (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn]
  norm_num

/-- The cardinal denominator `n^3 - (n-1)^3` is strictly positive for every
integer `n ≥ 2`.  This is the only non-vacuous side condition of the two-point
formula.

  对每个整数 `n ≥ 2`，基数分母 `n^3 - (n-1)^3` 严格为正。这是两点公式唯一
  非平凡的分母条件。 -/
lemma cardinalCube_denom_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < cardinalCube n - cardinalCube (n - 1) := by
  have h1 : 1 ≤ n := le_trans (by norm_num) hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_pred n h1
  unfold cardinalCube
  rw [hcast]
  nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]

/-- Non-vanishing of the cardinal denominator, in the form needed by
`field_simp`.

  `field_simp` 所需的基数分母非零形式。 -/
lemma cardinalCube_denom_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    cardinalCube n - cardinalCube (n - 1) ≠ 0 :=
  ne_of_gt (cardinalCube_denom_pos hn)

/-- **Elimination of the asymptotic amplitude.**  If a sequence `E` satisfies the
two inverse-cubic equations at successive cardinal numbers with the same limit
`Einf` and amplitude `A`, then the two-point formula returns exactly `Einf`.

This is the algebraic content of the Theory Card: it is not an assumption about
arbitrary energies, but a consequence of the two displayed equations.

  **消去渐近振幅。** 若序列 `E` 在相邻基数处满足两条具有相同极限 `Einf` 与振幅
  `A` 的三次反幂方程，则两点公式恰好返回 `Einf`。

  这是理论卡的代数内容：它不是关于任意能量的假设，而是两条所示方程的结果。 -/
theorem cubicExtrapolate_eq_of_model
    {E : ℕ → ℝ} {Einf A : ℝ} {n : ℕ}
    (h : IsCubicTwoPointModel E Einf A n) :
    cubicExtrapolate n (E n) (E (n - 1)) = Einf := by
  rcases h with ⟨hn, hEn, hEm⟩
  have h1n : 1 < n := lt_of_lt_of_le (by norm_num) hn
  have hnpos : 0 < n := lt_trans (by norm_num) h1n
  have hmpos : 0 < n - 1 := Nat.sub_pos_of_lt h1n
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hnpos)
  have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
  have hn3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn0
  have hm3 : ((n - 1 : ℕ) : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hm0
  have hden : cardinalCube n - cardinalCube (n - 1) ≠ 0 :=
    cardinalCube_denom_ne_zero hn
  have hd : ((n : ℝ) ^ 3 - ((n - 1 : ℕ) : ℝ) ^ 3) ≠ 0 := by
    simpa [cardinalCube] using hden
  unfold cubicExtrapolate cardinalCube
  rw [hEn, hEm]
  field_simp [hden, hn3, hm3]
  ring_nf

/-- The real value of the unit-carrying extrapolation is the scalar
extrapolation formula.

  带单位外推的实数值就是标量外推公式。 -/
@[simp] lemma cubicExtrapolateQuantity_val {d : Dimension} (n : ℕ)
    (En Em : Quantity d) :
    (cubicExtrapolateQuantity n En Em).val = cubicExtrapolate n En.val Em.val := rfl

/-- Unit-carrying form of `cubicExtrapolate_eq_of_model`, obtained by applying
the scalar theorem to the real values of the energy quantities.  This connects
the algebraic formula to the kernel `Quantity Dimension.energy` interface.

  `cubicExtrapolate_eq_of_model` 的带单位形式：对标量定理作用于能量量的实数值。
  这把代数公式与 kernel 的 `Quantity Dimension.energy` 接口连接起来。 -/
theorem cubicExtrapolateQuantity_eq_of_model
    {E : ℕ → Quantity Dimension.energy} {Einf : Quantity Dimension.energy}
    {A : ℝ} {n : ℕ}
    (hn : 2 ≤ n)
    (hEn : (E n).val = Einf.val + A / (n : ℝ) ^ 3)
    (hEm : (E (n - 1)).val = Einf.val + A / ((n - 1 : ℕ) : ℝ) ^ 3) :
    cubicExtrapolateQuantity n (E n) (E (n - 1)) = Einf := by
  ext
  simpa [cubicExtrapolateQuantity] using
    (cubicExtrapolate_eq_of_model
      (E := fun k : ℕ => (E k).val) (Einf := Einf.val) (A := A) (n := n)
      ⟨hn, hEn, hEm⟩)

end

end CORRCBS
