import Statements

set_option linter.unusedVariables false

/-!
# ChemRelation — proofs
-/

namespace ChemRelation

open scoped BigOperators

/-! ## The doubled quantum-number bridge -/

theorem jHalf_cast (tL tS : ℕ) :
    ((LS.jHalf tL tS : ℕ) : ℝ) = |(tL : ℝ) - (tS : ℝ)| := by
  unfold LS.jHalf
  rcases Nat.le_total tL tS with h | h
  · have hmax : tL.max tS = tS := max_eq_right h
    have hmin : tL.min tS = tL := min_eq_left h
    rw [hmax, hmin, Nat.cast_sub h, abs_sub_comm]
    exact (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))).symm
  · have hmax : tL.max tS = tL := max_eq_left h
    have hmin : tL.min tS = tS := min_eq_right h
    rw [hmax, hmin, Nat.cast_sub h]
    exact (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))).symm

theorem doubling (tL tS n : ℕ) :
    2 * (termOf tL tS).J n = (LS.jHalf tL tS : ℝ) + 2 * (n : ℝ) := by
  rw [jHalf_cast]
  unfold termOf ChemLean.Lande.TermData.J ChemLean.Lande.TermData.Jmin
  have h : (tL : ℝ) / 2 - (tS : ℝ) / 2 = ((tL : ℝ) - (tS : ℝ)) / 2 := by ring
  rw [h, abs_div]
  rw [show |(2 : ℝ)| = 2 by norm_num]
  ring

theorem min_half (tL tS : ℕ) :
    2 * min ((tL : ℝ) / 2) ((tS : ℝ) / 2) = (Nat.min tL tS : ℝ) := by
  rcases Nat.le_total tL tS with h | h
  · have hle : (tL : ℝ) ≤ (tS : ℝ) := by exact_mod_cast h
    have hminR : min ((tL : ℝ) / 2) ((tS : ℝ) / 2) = (tL : ℝ) / 2 :=
      min_eq_left (by linarith)
    have hminN : tL.min tS = tL := min_eq_left h
    rw [hminR, hminN]
    push_cast
    ring
  · have hle : (tS : ℝ) ≤ (tL : ℝ) := by exact_mod_cast h
    have hminR : min ((tL : ℝ) / 2) ((tS : ℝ) / 2) = (tS : ℝ) / 2 :=
      min_eq_right (by linarith)
    have hminN : tL.min tS = tS := min_eq_right h
    rw [hminR, hminN]
    push_cast
    ring

theorem allowed_iff (tL tS n : ℕ) :
    (termOf tL tS).AllowedLevel n ↔ n ≤ Nat.min tL tS := by
  have h := ChemLean.Lande.lande_allowed_iff (termOf tL tS) n
  rw [h]
  change (n : ℝ) ≤ 2 * min ((tL : ℝ) / 2) ((tS : ℝ) / 2) ↔ n ≤ Nat.min tL tS
  rw [min_half]
  exact Nat.cast_le

theorem level_count (tL tS : ℕ) :
    (LS.JValues tL tS).card = levelCount tL tS :=
  LS.jCard tL tS

/-! ## State count: the LS identity on the Landé ladder -/

theorem state_count (tL tS : ℕ) :
    ∑ n ∈ Finset.range (levelCount tL tS), weight tL tS n =
      (LS.termDimension tL tS : ℝ) := by
  have hsum : LS.coupledDimension tL tS =
      ∑ n ∈ Finset.range (Nat.min tL tS + 1), (LS.jHalf tL tS + 2 * n + 1) := by
    unfold LS.coupledDimension LS.JValues
    rw [Finset.sum_image (LS.image_inj tL tS)]
  have hR : ((LS.coupledDimension tL tS : ℕ) : ℝ) =
      ∑ n ∈ Finset.range (levelCount tL tS), ((LS.jHalf tL tS + 2 * n + 1 : ℕ) : ℝ) := by
    conv_lhs => rw [hsum]
    push_cast
    rfl
  have hterm : ∀ n ∈ Finset.range (levelCount tL tS),
      ((LS.jHalf tL tS + 2 * n + 1 : ℕ) : ℝ) = weight tL tS n := by
    intro n _
    unfold weight
    push_cast
    have hd := doubling tL tS n
    linarith
  have h1 : ((LS.coupledDimension tL tS : ℕ) : ℝ) = (LS.termDimension tL tS : ℝ) := by
    rw [LS.sum_identity]
  rw [← h1, hR]
  exact (Finset.sum_congr rfl hterm).symm

theorem partition (tL tS : ℕ) :
    (LS.termLevels tL tS).partitionFunction =
      ∑ n ∈ Finset.range (levelCount tL tS), weight tL tS n := by
  rw [LS.partition_eq_coupled]
  have h1 : ((LS.coupledDimension tL tS : ℕ) : ℝ) = (LS.termDimension tL tS : ℝ) := by
    rw [LS.sum_identity]
  rw [h1, ← state_count]

/-! ## Weighted second moment -/

theorem cube_weight_sum_real (D : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (D + 2 * (k : ℝ) + 1) * (D + 2 * (k : ℝ)) * (D + 2 * (k : ℝ) + 2)
      = (D + (m : ℝ) + 1) * ((m : ℝ) + 1) *
          ((D + (m : ℝ)) * (D + (m : ℝ) + 2) + (m : ℝ) * ((m : ℝ) + 2)) := by
  induction m with
  | zero => simp; ring
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

theorem sym_poly (tL tS : ℕ) :
    ((tL : ℝ) + 1) * ((tS : ℝ) + 1) *
        ((tL : ℝ) * ((tL : ℝ) + 2) + (tS : ℝ) * ((tS : ℝ) + 2))
      = (|(tL : ℝ) - (tS : ℝ)| + (Nat.min tL tS : ℝ) + 1) *
          ((Nat.min tL tS : ℝ) + 1) *
          ((|(tL : ℝ) - (tS : ℝ)| + (Nat.min tL tS : ℝ)) *
              (|(tL : ℝ) - (tS : ℝ)| + (Nat.min tL tS : ℝ) + 2) +
            (Nat.min tL tS : ℝ) * ((Nat.min tL tS : ℝ) + 2)) := by
  rcases Nat.le_total tL tS with h | h
  · have hmin : Nat.min tL tS = tL := min_eq_left h
    rw [hmin]
    have habs : |(tL : ℝ) - (tS : ℝ)| = (tS : ℝ) - (tL : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [habs]
    push_cast
    ring
  · have hmin : Nat.min tL tS = tS := min_eq_right h
    rw [hmin]
    have habs : |(tL : ℝ) - (tS : ℝ)| = (tL : ℝ) - (tS : ℝ) := by
      rw [abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [habs]
    push_cast
    ring

theorem weighted_moment (tL tS : ℕ) :
    ∑ n ∈ Finset.range (levelCount tL tS),
        weight tL tS n * ((termOf tL tS).J n * ((termOf tL tS).J n + 1)) =
      (LS.termDimension tL tS : ℝ) *
        ((termOf tL tS).L * ((termOf tL tS).L + 1) +
          (termOf tL tS).S * ((termOf tL tS).S + 1)) := by
  set D : ℝ := |(tL : ℝ) - (tS : ℝ)| with hD
  have hterm : ∀ n ∈ Finset.range (levelCount tL tS),
      weight tL tS n * ((termOf tL tS).J n * ((termOf tL tS).J n + 1)) =
        (D + 2 * (n : ℝ) + 1) * (D + 2 * (n : ℝ)) * (D + 2 * (n : ℝ) + 2) / 4 := by
    intro n _
    have hd : 2 * (termOf tL tS).J n = D + 2 * (n : ℝ) := by
      rw [hD, ← jHalf_cast]
      exact doubling tL tS n
    unfold weight
    rw [← hd]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  change (∑ k ∈ Finset.range (Nat.min tL tS + 1),
      (D + 2 * (k : ℝ) + 1) * (D + 2 * (k : ℝ)) * (D + 2 * (k : ℝ) + 2)) / 4 = _
  rw [cube_weight_sum_real D (Nat.min tL tS)]
  -- relate the closed form to the term dimension and L(L+1)+S(S+1)
  have hdim : (LS.termDimension tL tS : ℝ) = ((tL : ℝ) + 1) * ((tS : ℝ) + 1) := by
    unfold LS.termDimension
    push_cast
    ring
  have hL : (termOf tL tS).L = (tL : ℝ) / 2 := rfl
  have hS : (termOf tL tS).S = (tS : ℝ) / 2 := rfl
  rw [hdim, hL, hS]
  have hpoly := sym_poly tL tS
  have hmul : ((tL : ℝ) + 1) * ((tS : ℝ) + 1) *
        (((tL : ℝ) / 2) * ((tL : ℝ) / 2 + 1) + ((tS : ℝ) / 2) * ((tS : ℝ) / 2 + 1))
      = (|(tL : ℝ) - (tS : ℝ)| + (Nat.min tL tS : ℝ) + 1) * ((Nat.min tL tS : ℝ) + 1) *
          ((|(tL : ℝ) - (tS : ℝ)| + (Nat.min tL tS : ℝ)) *
              (|(tL : ℝ) - (tS : ℝ)| + (Nat.min tL tS : ℝ) + 2) +
            (Nat.min tL tS : ℝ) * ((Nat.min tL tS : ℝ) + 2)) / 4 := by
    rw [← hpoly]
    ring
  rw [hmul]

/-! ## Centre of gravity -/

theorem center_of_gravity (tL tS : ℕ) (A : ℝ) :
    ∑ n ∈ Finset.range (levelCount tL tS),
        weight tL tS n * (termOf tL tS).spinOrbitEnergy A ((termOf tL tS).J n) = 0 := by
  have hterm : ∀ n ∈ Finset.range (levelCount tL tS),
      weight tL tS n * (termOf tL tS).spinOrbitEnergy A ((termOf tL tS).J n) =
        A / 2 * (weight tL tS n * ((termOf tL tS).J n * ((termOf tL tS).J n + 1)) -
          weight tL tS n * ((termOf tL tS).L * ((termOf tL tS).L + 1) +
            (termOf tL tS).S * ((termOf tL tS).S + 1))) := by
    intro n _
    unfold weight ChemLean.Lande.TermData.spinOrbitEnergy
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  rw [weighted_moment tL tS]
  have h2 : ∑ n ∈ Finset.range (levelCount tL tS),
      weight tL tS n * ((termOf tL tS).L * ((termOf tL tS).L + 1) +
        (termOf tL tS).S * ((termOf tL tS).S + 1))
      = (LS.termDimension tL tS : ℝ) * ((termOf tL tS).L * ((termOf tL tS).L + 1) +
        (termOf tL tS).S * ((termOf tL tS).S + 1)) := by
    rw [← Finset.sum_mul, state_count]
  rw [h2]
  ring

/-! ## Telescoping the interval rule -/

theorem sum_range_sub_val (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (f (n + 1) - f n) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem telescoping (tL tS : ℕ) (A E0 : ℝ) :
    ∑ n ∈ Finset.range (Nat.min tL tS), A * (termOf tL tS).J (n + 1) =
      ((termOf tL tS).levelEnergy A E0 (Nat.min tL tS) -
        (termOf tL tS).levelEnergy A E0 0).val := by
  have hstep : ∀ n : ℕ,
      A * (termOf tL tS).J (n + 1) =
        ((termOf tL tS).levelEnergy A E0 (n + 1) -
          (termOf tL tS).levelEnergy A E0 n).val := by
    intro n
    have h := (termOf tL tS).levelEnergy_succ_sub A E0 n
    rw [h]
  calc ∑ n ∈ Finset.range (Nat.min tL tS), A * (termOf tL tS).J (n + 1)
      = ∑ n ∈ Finset.range (Nat.min tL tS),
          (((termOf tL tS).levelEnergy A E0 (n + 1)).val -
            ((termOf tL tS).levelEnergy A E0 n).val) :=
        Finset.sum_congr rfl (fun n _ => hstep n)
    _ = ((termOf tL tS).levelEnergy A E0 (Nat.min tL tS)).val -
          ((termOf tL tS).levelEnergy A E0 0).val :=
        sum_range_sub_val (fun k => ((termOf tL tS).levelEnergy A E0 k).val) (Nat.min tL tS)
    _ = ((termOf tL tS).levelEnergy A E0 (Nat.min tL tS) -
          (termOf tL tS).levelEnergy A E0 0).val := rfl

/-! ## Composite result -/

theorem Result : ResultStatement :=
  ⟨doubling, allowed_iff, level_count, state_count, partition,
   weighted_moment, center_of_gravity, telescoping⟩

/-! ## Concrete witness -/

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [termOf, weight, ChemLean.Lande.TermData.J, ChemLean.Lande.TermData.Jmin,
      ChemLean.Lande.TermData.levelEnergy, ChemLean.Lande.TermData.energyAt,
      ChemLean.Lande.TermData.spinOrbitEnergy] <;> norm_num

end ChemRelation
