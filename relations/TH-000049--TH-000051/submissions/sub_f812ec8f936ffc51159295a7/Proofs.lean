/-
  ChemRelation — proof module.

  Content: the Hylleraas functional has the completed-square decomposition

    H[t] − E_n⁽²⁾ = Σ_{m≠n} (E_m − E_n) (t_m + Re⟨m|V|n⟩/(E_m − E_n))²,

  so (i) it is bounded below by the second-order correction, (ii) the bound is
  attained at the real coefficients of right's first-order state, and (iii) the
  test vector `t = 0` recovers right's `secondOrderEnergy_nonpos_ground`.
  This is the left variational principle restricted to the complement of `ψ_n⁰`.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace ChemRelation

open scoped ComplexInnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖z‖² = (Re z)²` for a real matrix element. -/
lemma crossReal_sq_of_im_zero (V : H →ₗ[ℂ] H) (b : ι → H) {m n : ι}
    (hreal : (NDPT.matrixElement V b m n).im = 0) :
    ‖NDPT.matrixElement V b m n‖ ^ 2 = crossReal V b m n ^ 2 := by
  have h3 := Complex.normSq_apply (NDPT.matrixElement V b m n)
  simp only [crossReal]
  rw [← Complex.normSq_eq_norm_sq, h3, hreal]
  ring

/-- Per-term completed-square identity. -/
lemma hylTerm_identity (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) {n m : ι}
    (t : ι → ℝ) (hne : E m ≠ E n)
    (hreal : (NDPT.matrixElement V b m n).im = 0) :
    (E m - E n) * t m ^ 2 + 2 * t m * crossReal V b m n
        - ‖NDPT.matrixElement V b m n‖ ^ 2 / NDPT.levelGap E n m
      = (E m - E n) * (t m + crossReal V b m n / (E m - E n)) ^ 2 := by
  have h1 : E m - E n ≠ 0 := sub_ne_zero.mpr hne
  have h2 : E n - E m ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [crossReal_sq_of_im_zero V b hreal]
  simp only [NDPT.levelGap, crossReal]
  have h2' : E n - E m ≠ 0 := h2
  field_simp
  ring

/-- Completed-square decomposition of the Hylleraas functional. -/
lemma hylleraas_sub_secondOrder (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι)
    (hnd : ∀ m, m ≠ n → E m ≠ E n)
    (hreal : ∀ m, (NDPT.matrixElement V b m n).im = 0) (t : ι → ℝ) :
    hylleraas E V b n t - NDPT.secondOrderEnergy E V b n
      = ∑ m ∈ Finset.univ.erase n,
          (E m - E n) * (t m + crossReal V b m n / (E m - E n)) ^ 2 := by
  rw [hylleraas, NDPT.secondOrderEnergy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  exact hylTerm_identity E V b t (hnd m (Finset.ne_of_mem_erase hm)) (hreal m)

/-- The Hylleraas functional is bounded below by the second-order correction:
this is the variational principle of TH-000049 applied on the complement, where
every gap weight `E_m − E_n` is nonnegative. -/
lemma hylleraas_ge (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι)
    (hground : ∀ m, E n ≤ E m) (hnd : ∀ m, m ≠ n → E m ≠ E n)
    (hreal : ∀ m, (NDPT.matrixElement V b m n).im = 0) (t : ι → ℝ) :
    NDPT.secondOrderEnergy E V b n ≤ hylleraas E V b n t := by
  have hsub := hylleraas_sub_secondOrder E V b n hnd hreal t
  have hnn : 0 ≤ ∑ m ∈ Finset.univ.erase n,
      (E m - E n) * (t m + crossReal V b m n / (E m - E n)) ^ 2 :=
    Finset.sum_nonneg fun m _ => mul_nonneg (sub_nonneg.mpr (hground m)) (sq_nonneg _)
  linarith

/-- The zero test vector: the value of the Hylleraas functional at `t = 0`. -/
lemma hylleraas_zero (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) :
    hylleraas E V b n (fun _ => 0) = 0 := by
  simp [hylleraas]

/-- The zero test vector lies in the complement of the reference state. -/
lemma zero_in_complement (n : ι) : InComplement n (fun _ : ι => (0 : ℝ)) := rfl

/-- The Hylleraas functional only depends on the complement coordinates. -/
lemma hylleraas_complement_invariant (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H)
    (n : ι) (t : ι → ℝ) :
    hylleraas E V b n t
      = hylleraas E V b n (fun m => if m = n then 0 else t m) := by
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  simp [hmn]

/-- Right's `secondOrderEnergy_nonpos_ground` recovered as the `t = 0` value of
the variational functional. -/
theorem secondOrderEnergy_nonpos_via_variational (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : ι → H) (n : ι) (hground : ∀ m, E n ≤ E m)
    (hnd : ∀ m, m ≠ n → E m ≠ E n)
    (hreal : ∀ m, (NDPT.matrixElement V b m n).im = 0) :
    NDPT.secondOrderEnergy E V b n ≤ 0 := by
  have h := hylleraas_ge E V b n hground hnd hreal (fun _ => 0)
  rwa [hylleraas_zero] at h

/-- The real coefficient of `ψ_m⁰` in right's first-order state. -/
lemma firstOrderCoeffReal_eq (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) {n m : ι}
    (hne : E m ≠ E n) :
    firstOrderCoeffReal E V b n m = -crossReal V b m n / (E m - E n) := by
  have h1 : (NDPT.levelGap E n m : ℝ) ≠ 0 := by
    simp only [NDPT.levelGap]
    exact sub_ne_zero.mpr hne.symm
  have h2 : E m - E n ≠ 0 := sub_ne_zero.mpr hne
  simp only [firstOrderCoeffReal, crossReal, NDPT.levelGap]
  rw [Complex.div_ofReal_re]
  field_simp
  ring

/-- The minimiser cancels the shifted coordinate. -/
lemma hylMinimiser_shift (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) {m : ι}
    (hne : E m ≠ E n) :
    hylMinimiser E V b n m + crossReal V b m n / (E m - E n) = 0 := by
  have h1 : E m - E n ≠ 0 := sub_ne_zero.mpr hne
  simp only [hylMinimiser]
  field_simp
  ring

/-- The minimum of the Hylleraas functional is exactly the second-order energy,
attained at the real coefficients of right's first-order state. -/
theorem hylleraas_at_minimiser (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι)
    (hnd : ∀ m, m ≠ n → E m ≠ E n)
    (hreal : ∀ m, (NDPT.matrixElement V b m n).im = 0) :
    hylleraas E V b n (hylMinimiser E V b n) = NDPT.secondOrderEnergy E V b n := by
  have hsub := hylleraas_sub_secondOrder E V b n hnd hreal (hylMinimiser E V b n)
  have hzero : ∑ m ∈ Finset.univ.erase n,
      (E m - E n) * (hylMinimiser E V b n m + crossReal V b m n / (E m - E n)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [hylMinimiser_shift E V b n (hnd m (Finset.ne_of_mem_erase hm))]
    ring
  linarith

end ChemRelation
