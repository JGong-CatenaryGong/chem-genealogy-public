import Definitions
import Mathlib.Tactic.Linarith

/-!
# Bridge EINSTEIN ⟷ TRK: proof layer

Auxiliary lemmas linking the two interfaces.  Nothing here asserts a physical
identity: every link is one of the declared bridge premises B1–B4.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- **Bridge lemma (B1 + B2).** For a real hermitian position matrix the oscillator
strength of the upward transition `0 → 1` and that of the downward transition `1 → 0`
have equal absolute value, because the signed strengths differ by an overall sign.

桥引理（B1+B2）：实厄米位置矩阵下，向上跃迁 `0→1` 与向下跃迁 `1→0` 的振子强度绝对值相等，
因为带符号的振子强度仅相差一个整体符号。 -/
theorem strength_abs_swap {me hbarSq : ℝ} {E : Fin 2 → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : HermitianPosition x) :
    |TRK.oscillatorStrength me hbarSq E x 0 1|
      = |TRK.oscillatorStrength me hbarSq E x 1 0| := by
  have hneg : TRK.oscillatorStrength me hbarSq E x 0 1
      = - TRK.oscillatorStrength me hbarSq E x 1 0 := by
    unfold TRK.oscillatorStrength
    rw [hx 1 0]
    ring
  rw [hneg, abs_neg]

/-- **Bridge lemma (B1–B3).** Under the convention B1, real hermiticity B2 and a
nonvanishing upward strength B3, the Einstein detailed-balance relation between the two
induced coefficients holds exactly when the two degeneracies are equal.

桥引理（B1–B3）：在约定 B1、实厄米性 B2 与非零振子强度 B3 下，两个诱导系数之间的
Einstein 细平衡关系恰好等价于两个简并度相等。 -/
theorem detailedBalance_iff_eq {c me hbarSq : ℝ} {E : Fin 2 → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    {g1 g2 : ℝ} (hx : HermitianPosition x) (hc : c ≠ 0)
    (hf : NonvanishingStrength me hbarSq E x) :
    Einstein.detailedBalance g1 g2 (absorptionStrength c me hbarSq E x)
        (emissionStrength c me hbarSq E x) ↔ g1 = g2 := by
  have habs := strength_abs_swap (me := me) (hbarSq := hbarSq) (E := E) (x := x) hx
  have hf' : |TRK.oscillatorStrength me hbarSq E x 1 0| ≠ 0 := abs_ne_zero.mpr hf
  have hca : c * |TRK.oscillatorStrength me hbarSq E x 1 0| ≠ 0 :=
    mul_ne_zero hc hf'
  have hkey : ∀ a b : ℝ,
      a * (c * |TRK.oscillatorStrength me hbarSq E x 1 0|)
        = b * (c * |TRK.oscillatorStrength me hbarSq E x 1 0|) → a = b := by
    intro a b hab
    exact mul_right_cancel₀ hca hab
  unfold Einstein.detailedBalance absorptionStrength emissionStrength bFromStrength
  rw [habs]
  constructor
  · intro h
    exact hkey g1 g2 h
  · intro h
    rw [h]

end ChemRelation
