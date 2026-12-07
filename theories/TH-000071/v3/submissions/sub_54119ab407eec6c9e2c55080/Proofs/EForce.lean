import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory
namespace EDEN
abbrev Point := EuclideanSpace ℝ (Fin 3)

def coulombDirection (d v : Point) : ℝ :=
  inner ℝ d v / ‖d‖ ^ 3

def electronicGradient (ρ : Point → ℝ) (Z : ℝ) (R v : Point) : ℝ :=
  Z * ∫ r, ρ r * coulombDirection (R - r) v

def nuclearRepulsion {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point)
    (a : Fin n) (v : Point) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, Z a * Z b * coulombDirection (R a - R b) v

def nuclearEnergyPath {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point)
    (a : Fin n) (v : Point) (t : ℝ) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, Z a * Z b / ‖(R a - R b) + t • v‖

theorem pairEnergy_hasDerivAt (d v : Point) (q : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ => q / ‖d + t • v‖) (-(q * coulombDirection d v)) 0 := by
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hline : HasDerivAt (fun t : ℝ => d + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add d)
  have hs := hline.norm_sq.sqrt (by simpa using pow_ne_zero 2 hn)
  have hnorm : HasDerivAt (fun t : ℝ => ‖d + t • v‖)
      ((2 * inner ℝ d v) / (2 * ‖d‖)) 0 := by
    simpa only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] using hs
  have hquot := (hasDerivAt_const (0 : ℝ) q).div hnorm (by simpa using hn)
  convert hquot using 1
  simp [coulombDirection]
  field_simp

theorem nuclearEnergy_hasDerivAt {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point)
    (a : Fin n) (v : Point) (hsep : ∀ b, b ≠ a → R a ≠ R b) :
    HasDerivAt (nuclearEnergyPath Z R a v) (-nuclearRepulsion Z R a v) 0 := by
  unfold nuclearEnergyPath nuclearRepulsion
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum fun b hb =>
    pairEnergy_hasDerivAt _ _ _ (sub_ne_zero.mpr (hsep b (Finset.mem_erase.mp hb).1))

theorem force_and_balance {n : ℕ} (ρ : Point → ℝ) (Z : Fin n → ℝ)
    (R : Fin n → Point) (a : Fin n) (v : Point) (electronic : ℝ → ℝ)
    (hsep : ∀ b, b ≠ a → R a ≠ R b)
    (he : HasDerivAt electronic (electronicGradient ρ (Z a) (R a) v) 0) :
    let total := electronic + nuclearEnergyPath Z R a v;
    deriv total 0 = electronicGradient ρ (Z a) (R a) v - nuclearRepulsion Z R a v ∧
    -deriv total 0 = nuclearRepulsion Z R a v - electronicGradient ρ (Z a) (R a) v ∧
    (deriv total 0 = 0 ↔ electronicGradient ρ (Z a) (R a) v = nuclearRepulsion Z R a v) := by
  dsimp only
  rw [(he.add (nuclearEnergy_hasDerivAt Z R a v hsep)).deriv]
  exact ⟨by ring, by ring, by rw [← sub_eq_add_neg, sub_eq_zero]⟩

theorem outward_pair_positive (d : Point) (q : ℝ) (hd : d ≠ 0) (hq : 0 < q) :
    0 < -deriv (fun t : ℝ => q / ‖d + t • d‖) 0 := by
  rw [(pairEnergy_hasDerivAt d d q hd).deriv, neg_neg]
  exact mul_pos hq (div_pos (real_inner_self_pos.mpr hd) (pow_pos (norm_pos_iff.mpr hd) _))

theorem electronicGradient_congr_ae {ρ σ : Point → ℝ} (h : ρ =ᵐ[volume] σ)
    (Z : ℝ) (R v : Point) : electronicGradient ρ Z R v = electronicGradient σ Z R v := by
  unfold electronicGradient
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with r hr
  rw [hr]

theorem exists_outward_pair :
    ∃ d : Point, d ≠ 0 ∧ 0 < -deriv (fun t : ℝ => (1 : ℝ) / ‖d + t • d‖) 0 := by
  obtain ⟨d, hd⟩ := exists_ne (0 : Point)
  exact ⟨d, hd, outward_pair_positive d 1 hd zero_lt_one⟩

end EDEN


