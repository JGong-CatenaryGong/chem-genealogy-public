/-
  SCF 能量的指数基组外推（TH-000064）—— 证明层（第一部分：几何结构与辅助引理）

  中文：本文件证明指数模型的三项构成几何级数：$E_{n+1}-E_n=(E_n-E_{n-1})e^{-B}$，
        公比 $q=e^{-B}\in(0,1)$；并得到卡片比值 $r-1=q$。
  英文：This file proves that consecutive terms of the exponential model form a geometric progression
        $E_{n+1}-E_n=(E_n-E_{n-1})e^{-B}$ with common ratio $q=e^{-B}\in(0,1)$, and that the card's
        ratio obeys $r-1=q$.
-/
import Statements
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! ### 代数核心 / Algebraic core -/

/-- 核心恒等式：$(q-1)/(1-q^{-1})=-q$（$0<q<1$）。
    注意：由 $q(1-q^{-1})=q-1$ 直接得到的是 $(q-1)/(1-q^{-1})=q$；卡片中的分母
    $1-e^{B}=1-q^{-1}$ 只有在把 $e^{B}$ 换成 $q$ 时才会给出 $-q$。本定理记录的是
    真正成立的代数恒等式 $(q-1)/(1-q^{-1})=q$（$0<q<1$，即 $q\ne0$）。
    Core identity: $(q-1)/(1-q^{-1})=q$ for $0<q<1$. Note that $q(1-q^{-1})=q-1$ yields
    this identity; the card's denominator $1-e^{B}$ only yields $-q$ if $e^{B}$ is replaced by
    $q$, which is one of the premise gaps of the card. -/
theorem ratio_identity (q : ℝ) (hqpos : 0 < q) (hqlt : q < 1) :
    (q - 1) / (1 - q⁻¹) = q := by
  have hqne : q ≠ 0 := hqpos.ne'
  have hb : q * (1 - q⁻¹) = q - 1 := by
    rw [show q * (1 - q⁻¹) = q * 1 - q * q⁻¹ by rw [mul_sub]]
    rw [mul_inv_cancel₀ hqne, mul_one]
  have hden : (1 : ℝ) - q⁻¹ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hb
    have : q - 1 = 0 := hb.symm
    linarith
  rw [← hb, mul_div_cancel_right₀ _ hden]

namespace ChemLean.Theory.SCFBasisExtrapolation

open SCFExponentialModel

noncomputable section

/-- 指数能量的比值恒等：$e^{-B(m+1)}=e^{-B}\,e^{-Bm}$。
    Ratio identity for the exponential energies: $e^{-B(m+1)}=e^{-B}\,e^{-Bm}$. -/
theorem exp_succ (B : ℝ) (m : ℕ) :
    Real.exp (-(B * ((m : ℝ) + 1))) = Real.exp (-B) * Real.exp (-(B * (m : ℝ))) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- 公比在 $(0,1)$ 内（$B>0$）。 / The common ratio lies in $(0,1)$ (since $B>0$). -/
theorem exp_neg_mem (W : SCFExponentialModel) :
    0 < Real.exp (-W.exponent) ∧ Real.exp (-W.exponent) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  linarith [W.exponent_pos]

/-- 相邻能量差展开：$E_{m+1}-E_m = A e^{-Bm}(e^{-B}-1)$（$m$ 为 $n-1$ 的位置）。
    Adjacent difference: $E_{m+1}-E_m = A e^{-Bm}(e^{-B}-1)$ (with $m$ placed at $n-1$). -/
theorem energy_sub_hmid (W : SCFExponentialModel) (m : ℕ) :
    W.energy (m + 1) - W.energy m
      = W.amplitude * Real.exp (-W.exponent * (m : ℝ)) * (Real.exp (-W.exponent) - 1) := by
  unfold SCFExponentialModel.energy
  push_cast
  rw [exp_succ W.exponent m]
  ring_nf

/-- 几何级数结构：$E_{m+2}-E_{m+1}=(E_{m+1}-E_m)e^{-B}$。
    Geometric structure: $E_{m+2}-E_{m+1}=(E_{m+1}-E_m)e^{-B}$. -/
theorem energy_succ_sub_eq_ratio (W : SCFExponentialModel) (m : ℕ) :
    W.energy (m + 2) - W.energy (m + 1)
      = (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) := by
  unfold SCFExponentialModel.energy
  push_cast
  generalize hE : W.exponent = B
  have h1 : -(B * ((m : ℝ) + 2)) = -B + -(B * ((m : ℝ) + 1)) := by ring
  have h2 : -(B * ((m : ℝ) + 1)) = -B + -(B * (m : ℝ)) := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add]
  ring

/-- 分母 $E_n-E_{n-1}\neq0$ 由模型固定（$n\ge1$、$A\neq0$）。
    The denominator $E_n-E_{n-1}\neq0$ is fixed by the model ($n\ge1$, $A\neq0$). -/
theorem denom_ne_zero (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n) (hA : W.amplitude ≠ 0) :
    W.energy n - W.energy (n - 1) ≠ 0 := by
  have hx1 : W.energy n - W.energy (n - 1)
      = W.amplitude * Real.exp (-W.exponent * ((n - 1 : ℕ) : ℝ)) * (Real.exp (-W.exponent) - 1) := by
    unfold SCFExponentialModel.energy
    have hn1 : ((n : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      have h := Nat.succ_pred_eq_of_pos hn
      rw [← h]
      push_cast
      ring
    conv_lhs => rw [hn1]
    rw [show -(W.exponent * (((n - 1 : ℕ) : ℝ) + 1))
          = -W.exponent + (-W.exponent * ((n - 1 : ℕ) : ℝ)) by ring]
    rw [Real.exp_add]
    ring_nf
  rw [hx1]
  refine mul_ne_zero (mul_ne_zero hA (Real.exp_ne_zero _)) ?_
  have hq := exp_neg_mem W
  linarith [hq.2]

/-- 比值 $r-1=e^{-B}$（几何级数公比），对 $n\ge1$、$A\neq0$ 成立。
    The ratio satisfies $r-1=e^{-B}$ (the geometric common ratio) for $n\ge1$ and $A\neq0$. -/
theorem threePointRatio_sub_one_eq_exp (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) :
    threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1
      = Real.exp (-W.exponent) := by
  have hden := denom_ne_zero W hn hA
  have hgeo : W.energy (n + 1) - W.energy n
      = (W.energy n - W.energy (n - 1)) * Real.exp (-W.exponent) := by
    have h := energy_succ_sub_eq_ratio W (n - 1)
    rw [Nat.sub_add_cancel hn] at h
    have h2 : n - 1 + 2 = n + 1 := by omega
    rwa [h2] at h
  unfold threePointRatio
  rw [div_sub_one hden]
  rw [show W.energy (n + 1)
        = W.energy n + (W.energy n - W.energy (n - 1)) * Real.exp (-W.exponent) from by
      linarith [hgeo]]
  field_simp
  ring

end

end ChemLean.Theory.SCFBasisExtrapolation
