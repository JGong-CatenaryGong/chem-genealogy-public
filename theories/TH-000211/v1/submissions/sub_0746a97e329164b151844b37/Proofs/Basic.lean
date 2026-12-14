/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), technical lemmas.

  朗德自旋–轨道能级间隔规则：技术引理。

  Elementary properties of the `J` ladder, the scalar spin–orbit formula and the
  first-order levels:

  * ladder monotonicity and positivity: `J_succ`, `J_mono`, `Jmin_le_J`,
    `Jmin_lt_J_succ`, `J_pos`, `J_le_Jmax`;
  * the allowed range is cut at `L+S`: `AllowedLevel.mono`, `allowed_iff`;
  * the scalar form of the operator identity $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$:
    if `2 * LS = J(J+1) - L(L+1) - S(S+1)` then the spin–orbit energy equals `A * LS`
    (`spinOrbitEnergy_eq_of_two_mul`);
  * adjacent-level identities `spinOrbitEnergy_adjacent_diff` and
    `energyAt_adjacent_diff`; the discrete ladder form `levelEnergy_succ_sub`;
  * the kernel perturbation packaging `levelEnergy_eq_first_order`;
  * the sign criterion `interval_pos_iff` and strict monotonicity/antitonicity of the
    level ladder for positive/negative `A`.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Monotone.Basic

namespace ChemLean.Lande

open ChemLean.Kernel

noncomputable section

namespace TermData

variable (T : TermData)

/-! ### The ladder of allowed total angular momenta -/

/-- The ladder advances by one unit: $J_{n+1}=J_n+1$. -/
theorem J_succ (n : ℕ) : T.J (n + 1) = T.J n + 1 := by
  simp only [J, Nat.cast_add, Nat.cast_one]
  ring

/-- The ladder `J n` is monotone in `n`. -/
theorem J_mono : Monotone T.J := by
  intro n m h
  simp only [J]
  have h' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
  linarith

/-- $|L-S|\le J_n$. -/
theorem Jmin_le_J (n : ℕ) : T.Jmin ≤ T.J n := by
  simp only [J]
  exact le_add_of_nonneg_right (Nat.cast_nonneg n)

/-- The strict inequality $|L-S|<J_{n+1}$: every adjacent upper level has
    $J>|L-S|$, as required by the card. -/
theorem Jmin_lt_J_succ (n : ℕ) : T.Jmin < T.J (n + 1) := by
  simp only [J, Nat.cast_add, Nat.cast_one]
  linarith

/-- `J_{n+1} > 0`, so every adjacent interval has a nonzero larger quantum number. -/
theorem J_pos (n : ℕ) : 0 < T.J (n + 1) :=
  lt_of_le_of_lt (abs_nonneg _) (T.Jmin_lt_J_succ n)

/-- An allowed level has $J_n\le L+S$. -/
theorem J_le_Jmax {n : ℕ} (h : T.AllowedLevel n) : T.J n ≤ T.Jmax := h

/-- If level `m` is allowed, every lower level `n ≤ m` is allowed. -/
theorem AllowedLevel.mono {n m : ℕ} (h : n ≤ m) (hm : T.AllowedLevel m) :
    T.AllowedLevel n :=
  le_trans (T.J_mono h) hm

/-- The allowed range is exactly $0\le n\le 2\min(L,S)$:
    `J_n ≤ L+S` iff `n ≤ 2 min L S`. -/
theorem allowed_iff (n : ℕ) : T.AllowedLevel n ↔ (n : ℝ) ≤ 2 * min T.L T.S := by
  have h : T.Jmax - T.Jmin = 2 * min T.L T.S := by
    simp only [Jmax, Jmin]
    rcases le_total T.L T.S with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]
      ring
  simp only [AllowedLevel, J]
  constructor
  · intro hn
    linarith
  · intro hn
    linarith

/-! ### From the operator identity to the scalar formula -/

/-- Scalar form of $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$: if the eigenvalue `LS` of
    $\mathbf L\cdot\mathbf S$ satisfies
    `2 * LS = J(J+1) - L(L+1) - S(S+1)`, then the first-order spin–orbit energy
    $\frac A2[J(J+1)-L(L+1)-S(S+1)]$ equals `A * LS`. -/
theorem spinOrbitEnergy_eq_of_two_mul (A LS Jj : ℝ)
    (h : 2 * LS = Jj * (Jj + 1) - T.L * (T.L + 1) - T.S * (T.S + 1)) :
    T.spinOrbitEnergy A Jj = A * LS := by
  have h' : Jj * (Jj + 1) - T.L * (T.L + 1) - T.S * (T.S + 1) = 2 * LS := by
    linarith
  simp only [spinOrbitEnergy, h']
  ring

/-- The card's adjacent-level identity in scalar form:
    $E_J-E_{J-1}=A\,J$ for the spin–orbit part. -/
theorem spinOrbitEnergy_adjacent_diff (A Jj : ℝ) :
    T.spinOrbitEnergy A Jj - T.spinOrbitEnergy A (Jj - 1) = A * Jj := by
  simp only [spinOrbitEnergy]
  ring

/-- Adjacent-level identity for the full first-order levels, for real `J`:
    $E_J-E_{J-1}=A\,J$. -/
theorem energyAt_adjacent_diff (A E0 Jj : ℝ) :
    T.energyAt A E0 Jj - T.energyAt A E0 (Jj - 1) = ⟨A * Jj⟩ := by
  ext
  simp only [energyAt, spinOrbitEnergy, Energy.sub_val]
  ring

/-- Adjacent-level identity on the discrete ladder:
    $E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}$. -/
theorem levelEnergy_succ_sub (A E0 : ℝ) (n : ℕ) :
    T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n = ⟨A * T.J (n + 1)⟩ := by
  have hJ : T.J (n + 1) - 1 = T.J n := by
    rw [J_succ]
    ring
  calc
    T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n
        = T.energyAt A E0 (T.J (n + 1)) - T.energyAt A E0 (T.J (n + 1) - 1) := by
          rw [levelEnergy, levelEnergy, ← hJ]
    _ = ⟨A * T.J (n + 1)⟩ := T.energyAt_adjacent_diff A E0 (T.J (n + 1))

/-- The first-order level coincides with the kernel perturbation record evaluated at
    coupling parameter `1`, with vanishing second-order term. -/
theorem levelEnergy_eq_first_order (A E0 : ℝ) (n : ℕ) :
    T.levelEnergy A E0 n = ⟨(T.firstOrderPerturbation A E0 n).approxEnergy 1⟩ := by
  simp [levelEnergy, energyAt, spinOrbitEnergy, firstOrderPerturbation,
    PerturbationInterface.approxEnergy]

/-! ### Sign, ordering and monotonicity -/

/-- The sign of an adjacent interval is the sign of `A`, because the larger quantum
    number `J_{n+1}` is positive. -/
theorem interval_pos_iff (A E0 : ℝ) (n : ℕ) :
    0 < (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val ↔ 0 < A := by
  rw [T.levelEnergy_succ_sub]
  change 0 < A * T.J (n + 1) ↔ 0 < A
  constructor
  · intro h
    by_contra hA
    have hA' : A ≤ 0 := le_of_not_gt hA
    nlinarith [T.J_pos n]
  · intro hA
    exact mul_pos hA (T.J_pos n)

/-- For `A > 0` the level ladder is strictly increasing. -/
theorem levelEnergy_strictMono (A E0 : ℝ) (hA : 0 < A) :
    StrictMono fun n => (T.levelEnergy A E0 n).val := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact sub_pos.mp ((T.interval_pos_iff A E0 n).mpr hA)

/-- For `A < 0` the level ladder is strictly decreasing. -/
theorem levelEnergy_strictAnti (A E0 : ℝ) (hA : A < 0) :
    StrictAnti fun n => (T.levelEnergy A E0 n).val := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have h : (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val < 0 := by
    rw [T.levelEnergy_succ_sub]
    change (A * T.J (n + 1) : ℝ) < 0
    exact mul_neg_of_neg_of_pos hA (T.J_pos n)
  exact sub_neg.mp h

end TermData

end

end ChemLean.Lande
