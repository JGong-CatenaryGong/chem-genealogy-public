/-
  TH-000005 -- Jahn-Teller Effect (linear E⊗e model)
  Proofs.lean -- completing-the-square proof of the minimum energy and of the
  exact minimizer locus, plus non-vacuity / continuum witnesses.

  Lean 4.36.0 / mathlib v4.36.0.  No sorry, admit, custom axiom,
  native_decide or unsafe; only the three standard Lean axioms are used.
-/
import Definitions
import Statements
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 0

noncomputable section

namespace JT

/-- Qθ² + Qε² is nonnegative, so the principal square root is defined on it. -/
lemma qsq_nonneg (Qθ Qε : ℝ) : 0 ≤ qsq Qθ Qε := by
  unfold qsq
  positivity

/-- The radial coordinate is nonnegative. -/
lemma radius_nonneg (Qθ Qε : ℝ) : 0 ≤ radius Qθ Qε := by
  unfold radius
  exact Real.sqrt_nonneg _

/-- Squaring the radial coordinate recovers the squared distortion norm. -/
lemma radius_sq (Qθ Qε : ℝ) : (radius Qθ Qε) ^ 2 = qsq Qθ Qε := by
  unfold radius
  exact Real.sq_sqrt (qsq_nonneg Qθ Qε)

/-- The ring radius |g|/K is nonnegative whenever K > 0. -/
lemma ringRadius_nonneg (K g : ℝ) (hK : 0 < K) : 0 ≤ ringRadius K g := by
  unfold ringRadius
  exact div_nonneg (abs_nonneg g) (le_of_lt hK)

/-- The ring radius is strictly positive when additionally g ≠ 0. -/
lemma ringRadius_pos (K g : ℝ) (hK : 0 < K) (hg : g ≠ 0) :
    0 < ringRadius K g := by
  unfold ringRadius
  exact div_pos (abs_pos.mpr hg) hK

/-- Algebraic core: completing the square in the radial variable r,
    (K/2)r² - |g|r - (-g²/(2K)) = (K/2)(r - |g|/K)². -/
lemma radial_identity (K g r : ℝ) (hK : 0 < K) :
    (K / 2) * r ^ 2 - |g| * r - (-(g ^ 2 / (2 * K))) =
      (K / 2) * (r - ringRadius K g) ^ 2 := by
  unfold ringRadius
  have hK0 : K ≠ 0 := ne_of_gt hK
  have habs : |g| ^ 2 = g ^ 2 := by simpa using (sq_abs g)
  field_simp [hK0]
  nlinarith [habs]

/-- Key identity for the surface: E_-(Q) - E_min = (K/2)(ρ - |g|/K)². -/
lemma energy_sub_minEnergy (K g Qθ Qε : ℝ) (hK : 0 < K) :
    lowerSurface K g Qθ Qε - minEnergy K g =
      (K / 2) * (radius Qθ Qε - ringRadius K g) ^ 2 := by
  have hsq := radius_sq Qθ Qε
  have hri := radial_identity K g (radius Qθ Qε) hK
  unfold lowerSurface minEnergy
  nlinarith

/-- -g²/(2K) is a global lower bound of the lower adiabatic surface. -/
theorem minEnergy_le_lowerSurface (K g Qθ Qε : ℝ) (hK : 0 < K) :
    minEnergy K g ≤ lowerSurface K g Qθ Qε := by
  apply sub_nonneg.mp
  rw [energy_sub_minEnergy K g Qθ Qε hK]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Exact minimizer locus: E_-(Q) = E_min iff Q lies on the ring
    Qθ² + Qε² = (|g|/K)².  Both directions use the completed square. -/
theorem lowerSurface_eq_minEnergy_iff (K g Qθ Qε : ℝ) (hK : 0 < K) :
    lowerSurface K g Qθ Qε = minEnergy K g ↔
      qsq Qθ Qε = (ringRadius K g) ^ 2 := by
  have hsub := energy_sub_minEnergy K g Qθ Qε hK
  have hK2 : 0 < K / 2 := by positivity
  constructor
  · intro heq
    have hzero : lowerSurface K g Qθ Qε - minEnergy K g = 0 := by
      rw [heq]
      ring
    rw [hsub] at hzero
    have hsqzero : (radius Qθ Qε - ringRadius K g) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hK2)
    have hmul : (radius Qθ Qε - ringRadius K g) *
        (radius Qθ Qε - ringRadius K g) = 0 := by
      simpa [pow_two] using hsqzero
    have hr : radius Qθ Qε = ringRadius K g := by
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · linarith
    calc
      qsq Qθ Qε = (radius Qθ Qε) ^ 2 := (radius_sq Qθ Qε).symm
      _ = (ringRadius K g) ^ 2 := by rw [hr]
  · intro hs
    have hr2 : (radius Qθ Qε) ^ 2 = (ringRadius K g) ^ 2 := by
      rw [radius_sq, hs]
    have hr0 : 0 ≤ radius Qθ Qε := radius_nonneg Qθ Qε
    have ha0 : 0 ≤ ringRadius K g := ringRadius_nonneg K g hK
    have hfac : (radius Qθ Qε - ringRadius K g) *
        (radius Qθ Qε + ringRadius K g) = 0 := by
      nlinarith
    have hr : radius Qθ Qε = ringRadius K g := by
      rcases mul_eq_zero.mp hfac with h | h
      · nlinarith
      · nlinarith
    have hzero : lowerSurface K g Qθ Qε - minEnergy K g = 0 := by
      rw [hsub, hr]
      ring
    linarith

/-- Off the ring the surface value is strictly above the minimum. -/
theorem lowerSurface_gt_minEnergy_off_ring (K g Qθ Qε : ℝ) (hK : 0 < K)
    (hoff : qsq Qθ Qε ≠ (ringRadius K g) ^ 2) :
    minEnergy K g < lowerSurface K g Qθ Qε := by
  have hle := minEnergy_le_lowerSurface K g Qθ Qε hK
  refine lt_of_le_of_ne hle ?_
  intro hEq
  apply hoff
  exact (lowerSurface_eq_minEnergy_iff K g Qθ Qε hK).mp hEq.symm

/-- The declared minimum is attained (explicit witness on the ring). -/
theorem minEnergy_is_attained (K g : ℝ) (hK : 0 < K) :
    ∃ Qθ Qε : ℝ, lowerSurface K g Qθ Qε = minEnergy K g := by
  let a := ringRadius K g
  refine ⟨a, 0, ?_⟩
  apply (lowerSurface_eq_minEnergy_iff K g a 0 hK).mpr
  simp [a, qsq]

/-- Continuous ring: for K > 0 and g ≠ 0, every x with |x| ≤ |g|/K is the
    first component of some minimizer on the circle. -/
theorem ring_minimizer_family (K g x : ℝ) (hK : 0 < K) (hg : g ≠ 0)
    (hx : |x| ≤ ringRadius K g) :
    ∃ y : ℝ, lowerSurface K g x y = minEnergy K g ∧
      qsq x y = (ringRadius K g) ^ 2 := by
  let a := ringRadius K g
  have ha_pos : 0 < a := by simpa [a] using ringRadius_pos K g hK hg
  have ha : 0 ≤ a := le_of_lt ha_pos
  have hxa : x ^ 2 = |x| ^ 2 := by simpa using (sq_abs x).symm
  have hprod : 0 ≤ (a - |x|) * (a + |x|) :=
    mul_nonneg (sub_nonneg.mpr (by simpa [a] using hx)) (add_nonneg ha (abs_nonneg x))
  have hx2 : x ^ 2 ≤ a ^ 2 := by
    nlinarith
  let y := Real.sqrt (a ^ 2 - x ^ 2)
  have hnonneg : 0 ≤ a ^ 2 - x ^ 2 := by nlinarith
  have hy2 : y ^ 2 = a ^ 2 - x ^ 2 := by
    dsimp [y]
    exact Real.sq_sqrt hnonneg
  have hq : qsq x y = (ringRadius K g) ^ 2 := by
    unfold qsq
    change x ^ 2 + y ^ 2 = a ^ 2
    nlinarith
  refine ⟨y, ?_, ?_⟩
  · exact (lowerSurface_eq_minEnergy_iff K g x y hK).mpr hq
  · simpa [qsq] using hq

/-- Non-degeneracy: for K > 0 and g ≠ 0 the ring contains at least two
    distinct minimizers, so the minimum is not a single distorted geometry. -/
theorem ring_has_two_distinct_minimizers (K g : ℝ) (hK : 0 < K) (hg : g ≠ 0) :
    ∃ Q1 Q2 : ℝ × ℝ, Q1 ≠ Q2 ∧
      lowerSurface K g Q1.1 Q1.2 = minEnergy K g ∧
      lowerSurface K g Q2.1 Q2.2 = minEnergy K g := by
  let a := ringRadius K g
  have ha : 0 < a := by simpa [a] using ringRadius_pos K g hK hg
  refine ⟨(a, 0), (0, a), ?_, ?_, ?_⟩
  · intro h
    have h0 : a = (0 : ℝ) := by simpa using congrArg Prod.fst h
    linarith
  · exact (lowerSurface_eq_minEnergy_iff K g a 0 hK).mpr (by simp [a, qsq])
  · exact (lowerSurface_eq_minEnergy_iff K g 0 a hK).mpr (by simp [a, qsq])

/-- Explicit non-vacuity witnesses at K = 1, g = 1. -/
theorem nontriviality_witness : NontrivialityStatement := by
  have hK : (0 : ℝ) < 1 := by norm_num
  constructor
  · exact (lowerSurface_eq_minEnergy_iff 1 1 1 0 hK).mpr (by norm_num [qsq, ringRadius])
  constructor
  · exact (lowerSurface_eq_minEnergy_iff 1 1 0 1 hK).mpr (by norm_num [qsq, ringRadius])
  constructor
  · exact lowerSurface_gt_minEnergy_off_ring 1 1 0 0 hK (by norm_num [qsq, ringRadius])
  · rcases ring_has_two_distinct_minimizers 1 1 hK (by norm_num) with
      ⟨Q1, Q2, hne, h1, h2⟩
    exact ⟨Q1, Q2, hne, h1, h2⟩

end JT
