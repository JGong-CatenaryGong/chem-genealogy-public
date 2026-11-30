/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Proofs.Analysis: auxiliary results derived from the reported model.

  These results make precise the qualitative content of the Chinese statement
  (the deviation of the electrode potential from the standard potential is
  governed by the reaction quotient, and a larger reaction quotient lowers
  the potential logarithmically). All sign and domain conditions that are
  not stated in the Theory Card are kept as explicit hypotheses and are
  recorded in report.json (premise_gaps).

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements

namespace Nernst

/-! ### Deviation from the standard potential -/

/-- The deviation of the electrode potential from the standard potential is
$$E - E^O = -\frac{RT}{nF}\ln Q.$$ -/
theorem electrodePotential_sub_standard (E0 R T n F Q : ℝ) :
    electrodePotential E0 R T n F Q - E0 = -((R * T) / (n * F)) * Real.log Q := by
  simp only [electrodePotential]
  ring

/-- At the standard state $Q = 1$ the logarithmic term vanishes and the
potential equals the standard potential: $E = E^O$. This holds without any
sign hypothesis because Lean's division is total. -/
theorem electrodePotential_at_one (E0 R T n F : ℝ) :
    electrodePotential E0 R T n F 1 = E0 := by
  simp [electrodePotential]

/-! ### Sign of the deviation -/

/-- If $R,T,n,F > 0$ and $Q > 1$, then $\ln Q > 0$, so the potential lies
strictly below the standard potential: a larger reaction quotient lowers the
potential. -/
theorem electrodePotential_lt_standard_of_one_lt {E0 R T n F Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (hQ : 1 < Q) :
    electrodePotential E0 R T n F Q < E0 := by
  have hc : 0 < (R * T) / (n * F) := by positivity
  have hlog : 0 < Real.log Q := Real.log_pos hQ
  have h : 0 < (R * T) / (n * F) * Real.log Q := mul_pos hc hlog
  simp only [electrodePotential]
  linarith

/-- If $R,T,n,F > 0$ and $0 < Q < 1$, then $\ln Q < 0$, so the potential
lies strictly above the standard potential. -/
theorem electrodePotential_gt_standard_of_lt_one {E0 R T n F Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hQ₀ : 0 < Q) (hQ₁ : Q < 1) :
    E0 < electrodePotential E0 R T n F Q := by
  have hc : 0 < (R * T) / (n * F) := by positivity
  have hlog : Real.log Q < 0 := by
    rw [← Real.log_one]
    exact Real.log_lt_log hQ₀ hQ₁
  have h : (R * T) / (n * F) * Real.log Q < 0 := mul_neg_of_pos_of_neg hc hlog
  simp only [electrodePotential]
  linarith

/-! ### Monotonicity in the reaction quotient -/

/-- **Reaction-quotient monotonicity.** For positive $R,T,n,F$, the Nernst
potential is strictly decreasing in the reaction quotient on $Q > 0$: a
larger reaction quotient gives a strictly lower potential. This is the
formal content of "反应商越大，电位按对数关系降低". -/
theorem electrodePotential_strictAntiOn {E0 R T n F : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) :
    StrictAntiOn (electrodePotential E0 R T n F) (Set.Ioi 0) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hQ₁₂
  have hc : 0 < (R * T) / (n * F) := by positivity
  have hlog : Real.log Q₁ < Real.log Q₂ := Real.log_lt_log hQ₁ hQ₁₂
  have h : (R * T) / (n * F) * Real.log Q₁ < (R * T) / (n * F) * Real.log Q₂ :=
    mul_lt_mul_of_pos_left hlog hc
  simp only [electrodePotential]
  linarith

/-- Pointwise form of the monotonicity: for positive $R,T,n,F$ and
$0 < Q_1 < Q_2$, the potential at $Q_2$ is strictly lower than at $Q_1$. -/
theorem electrodePotential_lt_of_lt {E0 R T n F Q₁ Q₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (hQ₁ : 0 < Q₁) (hQ₁₂ : Q₁ < Q₂) :
    electrodePotential E0 R T n F Q₂ < electrodePotential E0 R T n F Q₁ :=
  electrodePotential_strictAntiOn (E0 := E0) (R := R) (T := T) (n := n) (F := F)
    hR hT hn hF hQ₁ (by simp only [Set.mem_Ioi]; linarith) hQ₁₂

/-! ### Inversion and the standard state -/

/-- The Nernst equation can be inverted for the reaction quotient: if
$Q > 0$, $RT \ne 0$ and $nF \ne 0$, then
$$Q = \exp\left(\frac{E^O - E}{RT/(nF)}\right).$$ -/
theorem reactionQuotient_eq_exp {E0 R T n F Q : ℝ}
    (hQ : 0 < Q) (hRT : R * T ≠ 0) (hnF : n * F ≠ 0) :
    Real.exp ((E0 - electrodePotential E0 R T n F Q) / ((R * T) / (n * F))) = Q := by
  have hc : (R * T) / (n * F) ≠ 0 := div_ne_zero hRT hnF
  have hdev : E0 - electrodePotential E0 R T n F Q =
      ((R * T) / (n * F)) * Real.log Q := by
    simp only [electrodePotential]
    ring
  rw [hdev, mul_div_cancel_left₀ (Real.log Q) hc, Real.exp_log hQ]

/-- On the physical domain $(Q > 0$, $RT/(nF) \ne 0)$, the potential equals
the standard potential exactly at the standard state $Q = 1$. -/
theorem electrodePotential_eq_standard_iff {E0 R T n F Q : ℝ}
    (hQ : 0 < Q) (hc : (R * T) / (n * F) ≠ 0) :
    electrodePotential E0 R T n F Q = E0 ↔ Q = 1 := by
  constructor
  · intro h
    have hzero : ((R * T) / (n * F)) * Real.log Q = 0 := by
      simp only [electrodePotential] at h
      linarith
    have hlog : Real.log Q = 0 := (mul_eq_zero.mp hzero).resolve_left hc
    rw [Real.log_eq_zero] at hlog
    rcases hlog with h | h | h
    · linarith
    · exact h
    · linarith
  · intro h
    rw [h]
    simp [electrodePotential]

/-! ### Non-vacuity of the monotonicity statement -/

/-- The strict anti-monotonicity is non-vacuous: with unit constants and
$E^O = 0$, the potential at $Q = e$ is strictly lower than at $Q = 1$
(concretely, $-1 < 0$). -/
theorem nontrivial_strict_decrease :
    electrodePotential 0 1 1 1 1 (Real.exp 1) <
      electrodePotential 0 1 1 1 1 1 :=
  electrodePotential_lt_of_lt (E0 := 0) (R := 1) (T := 1) (n := 1) (F := 1)
    one_pos one_pos one_pos one_pos one_pos
    (Real.one_lt_exp_iff.mpr zero_lt_one)

end Nernst
