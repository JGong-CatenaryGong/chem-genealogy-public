import Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section

open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

namespace R12F12

/-- The power-law decay sequence `n ↦ n^{-p}` is summable for `p ≥ 2`. -/
lemma summable_decay {p : ℕ} (hp : 2 ≤ p) : Summable (decay p) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (p : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp1
  convert h using 1
  ext n
  exact Real.rpow_neg (Nat.cast_nonneg n) (p : ℝ)

/-- Tail estimate for the `p`-series: for `p ≥ 2` and `L ≥ 1`,
`∑_{n ≥ 0} (n + L + 1)^{-p} ≤ 1/(p - 1) · L^{-(p - 1)}`. -/
lemma tsum_decay_tail_le {p : ℕ} (hp : 2 ≤ p) {L : ℕ} (hL : 1 ≤ L) :
    (∑' n : ℕ, decay p (n + L + 1)) ≤
      (1 / ((p : ℝ) - 1)) * decay (p - 1) L := by
  let f : ℝ → ℝ := fun x => x ^ (-(p : ℝ))
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.zero_le p
  have ha_anti : AntitoneOn f (Set.Ioi (0 : ℝ)) :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -(p : ℝ) ≤ 0)
  have hanti : AntitoneOn f (Set.Ici (L : ℝ)) := by
    refine ha_anti.mono ?_
    intro x hx
    exact lt_of_lt_of_le hLpos hx
  have hha : -(p : ℝ) < -1 := by linarith
  have hInt : IntegrableOn f (Set.Ioi (L : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (a := -(p : ℝ)) (c := (L : ℝ)) hha hLpos
  have hnonneg : ∀ t ∈ Set.Ioi (L : ℝ), 0 ≤ f t := by
    intro t ht
    exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have h := hanti.tsum_comp_add_le_integral L hInt hnonneg
  have hleft_eq : (∑' n : ℕ, f ↑(n + L + 1)) = ∑' n : ℕ, decay p (n + L + 1) := by
    apply tsum_congr
    intro n
    rfl
  rw [hleft_eq] at h
  have hInt_eq : (∫ x in Set.Ioi (L : ℝ), f x) =
      (1 / ((p : ℝ) - 1)) * decay (p - 1) L := by
    have hpow := integral_Ioi_rpow_of_lt (a := -(p : ℝ)) (c := (L : ℝ)) hha hLpos
    calc
      (∫ x in Set.Ioi (L : ℝ), f x) = -(L : ℝ) ^ (-(p : ℝ) + 1) / (-(p : ℝ) + 1) := hpow
      _ = (1 / ((p : ℝ) - 1)) * decay (p - 1) L := by
        have hp1le : 1 ≤ p := by omega
        have hexp : -(p : ℝ) + 1 = -(((p - 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_sub hp1le, Nat.cast_one]
          ring
        have hB : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp1le, Nat.cast_one]
        have hB0 : (((p - 1 : ℕ) : ℝ)) ≠ 0 := by
          rw [hB]
          linarith
        rw [hexp]
        change -(decay (p - 1) L) / (-(((p - 1 : ℕ) : ℝ))) =
          (1 / ((p : ℝ) - 1)) * decay (p - 1) L
        rw [hB]
        field_simp
  exact h.trans_eq hInt_eq

/-- If the channel increments obey `|a_ℓ| ≤ C ℓ^{-p}` with `p ≥ 2`, then the
series `∑ a_ℓ` is summable. -/
lemma summable_of_channel_bound {a : ℕ → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {C : ℝ}
    (hbound : ∀ ℓ : ℕ, 1 ≤ ℓ → |a ℓ| ≤ C * decay p ℓ) : Summable a := by
  have hdec : Summable (fun n : ℕ => decay p (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_decay hp)
  have hCdec : Summable (fun n : ℕ => C * decay p (n + 1)) := hdec.mul_left C
  have habs_shift : Summable (fun n : ℕ => |a (n + 1)|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ hCdec
    intro n
    exact hbound (n + 1) (by omega)
  have habs : Summable (fun n : ℕ => |a n|) := (summable_nat_add_iff 1).mp habs_shift
  exact summable_abs_iff.mp habs

/-- Core tail-summation theorem: if channel increments satisfy
`|a_ℓ| ≤ C ℓ^{-p}` for all `ℓ ≥ 1` with `p ≥ 2`, then the accumulated truncation
error is bounded by `C/(p - 1) · L^{-(p - 1)}` for every `L ≥ 1`. -/
theorem tail_error_bound_of_channel_decay {a : ℕ → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ ℓ : ℕ, 1 ≤ ℓ → |a ℓ| ≤ C * decay p ℓ) :
    Summable a ∧ ∀ L : ℕ, 1 ≤ L →
      |(∑' ℓ : ℕ, a ℓ) - ∑ k ∈ Finset.range (L + 1), a k| ≤
        (C / ((p : ℝ) - 1)) * decay (p - 1) L := by
  have hsum : Summable a := summable_of_channel_bound hp hbound
  refine ⟨hsum, ?_⟩
  intro L hL
  have hsplit : (∑' ℓ : ℕ, a ℓ) - ∑ k ∈ Finset.range (L + 1), a k =
      ∑' k : ℕ, a (k + (L + 1)) := by
    have hs := hsum.sum_add_tsum_nat_add (L + 1)
    linarith
  rw [hsplit]
  have hsum_abs : Summable (fun i : ℕ => |a i|) := summable_abs_iff.mpr hsum
  have htail_abs : Summable (fun k : ℕ => |a (k + (L + 1))|) :=
    (summable_nat_add_iff (L + 1)).mpr hsum_abs
  have htail_norm : Summable (fun k : ℕ => ‖a (k + (L + 1))‖) := by
    simpa only [Real.norm_eq_abs] using htail_abs
  have hnorm := norm_tsum_le_tsum_norm (f := fun k : ℕ => a (k + (L + 1))) htail_norm
  have hdec_tail : Summable (fun k : ℕ => decay p (k + (L + 1))) :=
    (summable_nat_add_iff (L + 1)).mpr (summable_decay hp)
  have hCdec_tail : Summable (fun k : ℕ => C * decay p (k + (L + 1))) :=
    hdec_tail.mul_left C
  have hpt : ∀ k : ℕ, ‖a (k + (L + 1))‖ ≤ C * decay p (k + (L + 1)) := by
    intro k
    rw [Real.norm_eq_abs]
    exact hbound (k + (L + 1)) (by omega)
  have hsum_le : (∑' k : ℕ, ‖a (k + (L + 1))‖) ≤
      ∑' k : ℕ, C * decay p (k + (L + 1)) :=
    Summable.tsum_le_tsum hpt htail_norm hCdec_tail
  have htsum_mul : (∑' k : ℕ, C * decay p (k + (L + 1))) =
      C * ∑' k : ℕ, decay p (k + (L + 1)) := by
    rw [tsum_mul_left]
  have htail_decay_le : (∑' k : ℕ, decay p (k + (L + 1))) ≤
      (1 / ((p : ℝ) - 1)) * decay (p - 1) L := by
    have h := tsum_decay_tail_le hp hL
    simpa only [Nat.add_assoc] using h
  calc |∑' k : ℕ, a (k + (L + 1))|
      = ‖∑' k : ℕ, a (k + (L + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖a (k + (L + 1))‖ := hnorm
    _ ≤ ∑' k : ℕ, C * decay p (k + (L + 1)) := hsum_le
    _ = C * ∑' k : ℕ, decay p (k + (L + 1)) := htsum_mul
    _ ≤ C * ((1 / ((p : ℝ) - 1)) * decay (p - 1) L) := by
        exact mul_le_mul_of_nonneg_left htail_decay_le hC.le
    _ = (C / ((p : ℝ) - 1)) * decay (p - 1) L := by ring

end R12F12
