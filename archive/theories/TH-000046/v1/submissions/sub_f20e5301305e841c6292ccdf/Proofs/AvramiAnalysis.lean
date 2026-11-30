/-
  Theory TH-000046 — Avrami Equation (Avrami 相变动力学方程)
  Proof module: auxiliary consistency checks derived from the reported model.

  These results add no new physical claims beyond TH-000046. They verify that
  the formalized model behaves on $\mathbb{R}$ exactly as the literature uses
  the Avrami law: $0 < X(t) < 1$ for $t > 0$, $X(0) = 0$, strict increase in
  time, and the Avrami-plot linearization
  $\log(-\log(1 - X(t))) = \log k + n \log t$.
-/
import Mathlib
import Statements

namespace Avrami

/-! ### Basic range checks -/

/-- The Avrami fraction is always $< 1$, because the exponential factor is
strictly positive. -/
theorem transformedFraction_lt_one (k n t : ℝ) :
    transformedFraction k n t < 1 := by
  have h := Real.exp_pos (-(k * t ^ n))
  simp only [transformedFraction]
  linarith

/-- For $k > 0$ and $t > 0$ the transformed fraction is positive (any real
exponent $n$ is allowed here). -/
theorem transformedFraction_pos {k n t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    0 < transformedFraction k n t := by
  have hktn : 0 < k * t ^ n := mul_pos hk (Real.rpow_pos_of_pos ht n)
  have hlt : Real.exp (-(k * t ^ n)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_strictMono (by linarith)
  have hpos := Real.exp_pos (-(k * t ^ n))
  simp only [transformedFraction]
  linarith

/-- For $n \neq 0$ the model starts untransformed: $X(0) = 0$. -/
theorem transformedFraction_at_zero {k n : ℝ} (hn : n ≠ 0) :
    transformedFraction k n 0 = 0 := by
  simp only [transformedFraction, Real.zero_rpow hn, mul_zero, neg_zero,
    Real.exp_zero, sub_self]

/-! ### Monotonicity on the physical time domain -/

/-- For $k > 0$ and $n > 0$ the transformed fraction is strictly increasing
in time on $t > 0$. -/
theorem transformedFraction_strictMonoOn {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    StrictMonoOn (transformedFraction k n) (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have hpow : a ^ n < b ^ n := by
    rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos hb0]
    exact Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (Real.log_lt_log ha0 hab) hn)
  have hkap : k * a ^ n < k * b ^ n := mul_lt_mul_of_pos_left hpow hk
  have h2 : Real.exp (-(k * b ^ n)) < Real.exp (-(k * a ^ n)) :=
    Real.exp_strictMono (by linarith)
  simp only [transformedFraction]
  linarith

/-! ### Avrami-plot linearization -/

/-- **Avrami-plot linearization** (derived from the reported equation): for
$k > 0$ and $t > 0$,
$\log\bigl(-\log\bigl(1 - X(t)\bigr)\bigr) = \log k + n \log t$.  This is the
identity behind the standard Avrami plot used to read off the exponent. -/
theorem avramiPlot {k n t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    Real.log (-(Real.log (1 - transformedFraction k n t)))
      = Real.log k + n * Real.log t := by
  have htn : 0 < t ^ n := Real.rpow_pos_of_pos ht n
  have hxeq : 1 - transformedFraction k n t = Real.exp (-(k * t ^ n)) := by
    simp only [transformedFraction]
    ring
  have hlog1 : Real.log (1 - transformedFraction k n t) = -(k * t ^ n) := by
    rw [hxeq, Real.log_exp]
  have hL : -(Real.log (1 - transformedFraction k n t)) = k * t ^ n := by
    rw [hlog1]
    ring
  rw [hL, Real.log_mul (ne_of_gt hk) (ne_of_gt htn),
    Real.rpow_def_of_pos ht, Real.log_exp]
  ring

end Avrami
