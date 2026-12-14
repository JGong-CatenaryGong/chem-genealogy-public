/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), card-facing results.

  朗德自旋–轨道能级间隔规则：理论卡面向结果。

  The model is fixed in `Definitions.lean`: one Russell–Saunders term `T : TermData`
  with fixed quantum numbers $L,S\ge 0$, allowed total angular momenta
  $J_n=|L-S|+n$ with `T.AllowedLevel n` (i.e. $J_n\le L+S$), spin–orbit coefficient
  $A$ in joules, unperturbed term energy $E_0$ in joules, and first-order levels
  $$E_{J}=E_0+\frac A2\left[J(J+1)-L(L+1)-S(S+1)\right].$$

  Main results:

  * `lande_interval_rule` — primary theorem: for every adjacent allowed pair with
    $J_{n+1}>|L-S|$, $E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}$.
  * `lande_interval_rule_real` — the same identity in the card's real-`J` form
    $E_J-E_{J-1}=A\,J$.
  * `lande_second_difference` — consecutive splittings differ by `A`, so the splittings
    form an arithmetic progression.
  * `lande_interval_ratio`, `lande_intervals_proportional` — adjacent splittings are
    proportional to the larger $J$: their ratio is `J_{n+2}/J_{n+1}`.
  * `lande_splitting_recovers_A` — any adjacent splitting determines `A` as
    $(E_{J_{n+1}}-E_{J_n})/J_{n+1}$.
  * `lande_interval_pos_iff`, `lande_monotone_of_pos`, `lande_antitone_of_neg`,
    `lande_order_reversal` — the sign of `A` fixes the sign of every splitting; changing
    the sign of `A` reverses the level order.
  * `lande_level_difference` — level differences are independent of $L,S$ and $E_0$ and
    depend only on $A$ and the two $J$ values.
  * `lande_E0_shift`, `lande_interval_linear_in_A` — common shift of all levels by `E0`
    and linear scaling of splittings by `A`.
  * `lande_allowed_iff` — the allowed ladder is exactly $0\le n\le 2\min(L,S)$.
  * `lande_spin_orbit_energy_from_operator` — if the eigenvalue `LS` of
    $\mathbf L\cdot\mathbf S$ satisfies
    $2\,LS=J(J+1)-L(L+1)-S(S+1)$, then the first-order energy is `A * LS`; this is the
    scalar bridge from the operator identity proved in `Proofs/Operator.lean`.
  * `lande_levelEnergy_eq_first_order` — the level is the shared kernel perturbation
    record with $E_2=0$.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Mathlib.Tactic.FieldSimp

namespace ChemLean.Lande

open ChemLean.Kernel

noncomputable section

/-! ### The interval rule -/

/-- Primary theorem: within one Russell–Saunders term, for every adjacent allowed pair
    with larger quantum number $J_{n+1}>|L-S|$,
    $$E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}.$$
    The hypothesis `hallow` records that the upper level belongs to the allowed range
    $J=|L-S|,\dots,L+S$; the lower level is then allowed as well. -/
theorem lande_interval_rule (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n = ⟨A * T.J (n + 1)⟩ := by
  have _hprev : T.AllowedLevel n := TermData.AllowedLevel.mono T (Nat.le_succ n) hallow
  exact T.levelEnergy_succ_sub A E0 n

/-- The card's real-`J` form of the interval rule:
    $E_J-E_{J-1}=A\,J$. -/
theorem lande_interval_rule_real (T : TermData) (A E0 Jj : ℝ) :
    T.energyAt A E0 Jj - T.energyAt A E0 (Jj - 1) = ⟨A * Jj⟩ :=
  T.energyAt_adjacent_diff A E0 Jj

/-- Consecutive splittings differ by `A`:
    $(E_{J_{n+2}}-E_{J_{n+1}})-(E_{J_{n+1}}-E_{J_n})=A.$ -/
theorem lande_second_difference (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 2)) :
    (T.levelEnergy A E0 (n + 2) - T.levelEnergy A E0 (n + 1)) -
        (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n) = ⟨A⟩ := by
  have h1 : T.AllowedLevel (n + 1) := TermData.AllowedLevel.mono T (Nat.le_succ (n + 1)) hallow
  have _h0 : T.AllowedLevel n := TermData.AllowedLevel.mono T (Nat.le_succ n) h1
  rw [lande_interval_rule T A E0 (n + 1) hallow, lande_interval_rule T A E0 n h1]
  ext
  simp only [TermData.J, Nat.cast_add, Nat.cast_one, Energy.sub_val]
  ring

/-- Adjacent splittings are proportional to the larger $J$: for `A ≠ 0`,
    $$\frac{E_{J_{n+1}}-E_{J_n}}{E_{J_{m+1}}-E_{J_m}}
      =\frac{J_{n+1}}{J_{m+1}}.$$ -/
theorem lande_interval_ratio (T : TermData) (A E0 : ℝ) (n m : ℕ)
    (hallow_n : T.AllowedLevel (n + 1)) (hallow_m : T.AllowedLevel (m + 1))
    (hA : A ≠ 0) :
    (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val /
        (T.levelEnergy A E0 (m + 1) - T.levelEnergy A E0 m).val =
      T.J (n + 1) / T.J (m + 1) := by
  have _hn : T.AllowedLevel (n + 1) := hallow_n
  have _hm : T.AllowedLevel (m + 1) := hallow_m
  rw [T.levelEnergy_succ_sub, T.levelEnergy_succ_sub]
  change (A * T.J (n + 1)) / (A * T.J (m + 1)) =
    T.J (n + 1) / T.J (m + 1)
  field_simp [hA]

/-- Cross-multiplied form of the interval rule:
    $J_{n+1}\,(E_{J_{n+2}}-E_{J_{n+1}})=J_{n+2}\,(E_{J_{n+1}}-E_{J_n}).$ -/
theorem lande_intervals_proportional (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 2)) :
    T.J (n + 1) * (T.levelEnergy A E0 (n + 2) - T.levelEnergy A E0 (n + 1)).val =
      T.J (n + 2) * (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val := by
  have h1 : T.AllowedLevel (n + 1) := TermData.AllowedLevel.mono T (Nat.le_succ (n + 1)) hallow
  have _h0 : T.AllowedLevel n := TermData.AllowedLevel.mono T (Nat.le_succ n) h1
  rw [T.levelEnergy_succ_sub, T.levelEnergy_succ_sub]
  change T.J (n + 1) * (A * T.J (n + 2)) =
    T.J (n + 2) * (A * T.J (n + 1))
  ring

/-- Any adjacent splitting determines the coefficient:
    $A=(E_{J_{n+1}}-E_{J_n})/J_{n+1}$. -/
theorem lande_splitting_recovers_A (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val / T.J (n + 1) = A := by
  have _h : T.AllowedLevel (n + 1) := hallow
  rw [T.levelEnergy_succ_sub]
  change (A * T.J (n + 1)) / T.J (n + 1) = A
  field_simp [(T.J_pos n).ne']

/-! ### Sign and ordering -/

/-- The sign of an adjacent splitting equals the sign of `A`. -/
theorem lande_interval_pos_iff (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    0 < (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val ↔ 0 < A := by
  have _h : T.AllowedLevel (n + 1) := hallow
  exact T.interval_pos_iff A E0 n

/-- For `A > 0` the level ladder is strictly increasing on the allowed range. -/
theorem lande_monotone_of_pos (T : TermData) (A E0 : ℝ) (hA : 0 < A) :
    StrictMonoOn (fun n => (T.levelEnergy A E0 n).val) {n | T.AllowedLevel n} :=
  (T.levelEnergy_strictMono A E0 hA).strictMonoOn _

/-- For `A < 0` the level ladder is strictly decreasing on the allowed range. -/
theorem lande_antitone_of_neg (T : TermData) (A E0 : ℝ) (hA : A < 0) :
    StrictAntiOn (fun n => (T.levelEnergy A E0 n).val) {n | T.AllowedLevel n} :=
  (T.levelEnergy_strictAnti A E0 hA).strictAntiOn _

/-- Changing the sign of `A` reverses the order of an adjacent pair: if `A > 0 > B`,
    then the `B`-levels decrease while the `A`-levels increase. -/
theorem lande_order_reversal (T : TermData) (A B E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) (hA : 0 < A) (hB : B < 0) :
    (T.levelEnergy B E0 (n + 1)).val < (T.levelEnergy B E0 n).val ∧
      (T.levelEnergy A E0 n).val < (T.levelEnergy A E0 (n + 1)).val := by
  have _h : T.AllowedLevel (n + 1) := hallow
  constructor
  · have h : (T.levelEnergy B E0 (n + 1) - T.levelEnergy B E0 n).val < 0 := by
      rw [T.levelEnergy_succ_sub]
      change (B * T.J (n + 1) : ℝ) < 0
      exact mul_neg_of_neg_of_pos hB (T.J_pos n)
    exact sub_neg.mp h
  · exact sub_pos.mp ((T.interval_pos_iff A E0 n).mpr hA)

/-! ### Independence of the term quantum numbers and the unperturbed energy -/

/-- Level differences depend only on `A` and the two total angular momenta; the term
    quantum numbers $L,S$ cancel:
    $$E_{J_n}-E_{J_m}=\frac A2\left[J_n(J_n+1)-J_m(J_m+1)\right].$$ -/
theorem lande_level_difference (T : TermData) (A E0 : ℝ) (n m : ℕ)
    (hallow_n : T.AllowedLevel n) (hallow_m : T.AllowedLevel m) :
    (T.levelEnergy A E0 n - T.levelEnergy A E0 m).val =
      A / 2 * (T.J n * (T.J n + 1) - T.J m * (T.J m + 1)) := by
  have _hn : T.AllowedLevel n := hallow_n
  have _hm : T.AllowedLevel m := hallow_m
  simp only [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
    Energy.sub_val]
  ring

/-- Shifting the unperturbed term energy shifts every level by the same amount:
    all splittings are unchanged. -/
theorem lande_E0_shift (T : TermData) (A E0 E0' : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel n) :
    (T.levelEnergy A E0' n - T.levelEnergy A E0 n).val = E0' - E0 := by
  have _h : T.AllowedLevel n := hallow
  simp [TermData.levelEnergy, TermData.energyAt, Energy.sub_val]

/-- Splittings scale linearly with the spin–orbit coefficient; the unperturbed term
    energy cancels. -/
theorem lande_interval_linear_in_A (T : TermData) (c A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    (T.levelEnergy (c * A) E0 (n + 1) - T.levelEnergy (c * A) E0 n).val =
      c * (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val := by
  have _h : T.AllowedLevel (n + 1) := hallow
  rw [T.levelEnergy_succ_sub, T.levelEnergy_succ_sub]
  change (c * A) * T.J (n + 1) = c * (A * T.J (n + 1))
  ring

/-! ### Allowed range and the scalar bridge from the operator identity -/

/-- The allowed total angular momenta are exactly $J_n=|L-S|+n$ with
    $0\le n\le 2\min(L,S)$, i.e. $J=|L-S|,\dots,L+S$. -/
theorem lande_allowed_iff (T : TermData) (n : ℕ) :
    T.AllowedLevel n ↔ (n : ℝ) ≤ 2 * min T.L T.S :=
  T.allowed_iff n

/-- Scalar bridge from $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$: if the eigenvalue `LS`
    of $\mathbf L\cdot\mathbf S$ satisfies
    $2\,LS=J(J+1)-L(L+1)-S(S+1)$, then the first-order spin–orbit energy is `A * LS`. -/
theorem lande_spin_orbit_energy_from_operator (T : TermData) (A LS Jj : ℝ)
    (h : 2 * LS = Jj * (Jj + 1) - T.L * (T.L + 1) - T.S * (T.S + 1)) :
    T.spinOrbitEnergy A Jj = A * LS :=
  T.spinOrbitEnergy_eq_of_two_mul A LS Jj h

/-- The first-order level is the shared kernel perturbation record evaluated at coupling
    parameter `1`, with vanishing second-order term. -/
theorem lande_levelEnergy_eq_first_order (T : TermData) (A E0 : ℝ) (n : ℕ) :
    T.levelEnergy A E0 n = ⟨(T.firstOrderPerturbation A E0 n).approxEnergy 1⟩ :=
  T.levelEnergy_eq_first_order A E0 n

end

end ChemLean.Lande
