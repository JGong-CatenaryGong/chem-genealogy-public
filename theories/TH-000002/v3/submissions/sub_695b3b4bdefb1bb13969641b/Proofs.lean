/-
  ChemRelation — Proofs for the relation probe between TH-000002 (CI) and
  TH-000103 (SHG phase matching).

  All results below are conditional on the explicit bridge structures of
  `Definitions.lean`; no custom axiom is introduced and no `sorry` is used.

  Main mathematical contents / 主要内容:
  * the CI zero locus in splitting coordinates is a single point
    (`splittingGap_eq_zero_iff`);
  * the SHG zero locus at fixed nonzero mismatch is a discrete lattice
    (`shg_zero_iff`) and the quarter-period value is nonzero
    (`shg_quarter_period_ne_zero`);
  * no polynomial bridge can make the CI gap squared proportional to the SHG
    intensity (`no_proportional_bridge`);
  * no polynomial bridge can align the CI degeneracy locus with the SHG
    zero-conversion locus (`no_zero_locus_bridge`).

  The two no-go theorems are the formal evidence for the `not_established`
  verdict: they exclude the only nontrivial algebraic bridges admitted by the
  declared candidate space.  They are *not* a claim that the two theories are
  unrelated; arbitrary-function bridges are excluded from the candidate space
  as unfalsifiable (see `Definitions.lean` and `report.json`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

namespace ChemRelation

/-! ### The CI zero locus in splitting coordinates -/

/-- The square of the CI splitting gap is four times the squared Euclidean
norm of the detuning/coupling pair:
`CI.splittingGap x y ^ 2 = 4 * (x^2 + y^2)`. -/
theorem splittingGap_sq (x y : ℝ) :
    CI.splittingGap x y ^ 2 = 4 * (x ^ 2 + y ^ 2) := by
  unfold CI.splittingGap
  have h : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  rw [mul_pow, Real.sq_sqrt h]
  norm_num

/-- **CI zero locus.**  The splitting gap vanishes exactly at the origin of
the detuning/coupling plane.  Equivalently, `CI.gap a b d = 0` iff `a = d` and
`b = 0` (the card's degeneracy criterion, already proved as
`CI.gap_eq_zero_iff`). -/
theorem splittingGap_eq_zero_iff (x y : ℝ) :
    CI.splittingGap x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hsq : CI.splittingGap x y ^ 2 = 0 := by rw [h]; ring
    rw [splittingGap_sq] at hsq
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩
  · rintro ⟨rfl, rfl⟩
    simp [CI.splittingGap]

/-- The CI zero locus in the card's own coordinates: the gap vanishes exactly
when the diagonal energies coincide and the coupling vanishes.  This is a
verbatim re-export of the accepted left result `CI.gap_eq_zero_iff`. -/
theorem left_degeneracy_criterion (a b d : ℝ) :
    CI.gap a b d = 0 ↔ a = d ∧ b = 0 :=
  CI.gap_eq_zero_iff a b d

/-! ### The SHG zero locus and its nonvanishing quarter period -/

/-- At a quarter of the phase-matching period, the SHG intensity is
`4 η I₁² / Δk²`.  This is the value used to separate the two zero-locus
structures. -/
theorem shg_quarter_period (η I1 dk : ℝ) (hdk : dk ≠ 0) :
    SHG.shgIntensity η I1 (Real.pi / dk) dk = 4 * η * I1 ^ 2 / dk ^ 2 := by
  rw [SHG.shgIntensity_eq_sin_form η I1 dk (Real.pi / dk) hdk]
  have harg : dk * (Real.pi / dk) / 2 = Real.pi / 2 := by
    field_simp
  rw [harg, Real.sin_pi_div_two]
  ring

/-- The quarter-period value is nonzero whenever `η`, `I₁` and `Δk` are
nonzero. -/
theorem shg_quarter_period_ne_zero (η I1 dk : ℝ)
    (hdk : dk ≠ 0) (hη : η ≠ 0) (hI1 : I1 ≠ 0) :
    SHG.shgIntensity η I1 (Real.pi / dk) dk ≠ 0 := by
  rw [shg_quarter_period η I1 dk hdk]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hη) (pow_ne_zero 2 hI1))
    (pow_ne_zero 2 hdk)

/-- **SHG zero locus.**  For a fixed nonzero mismatch, nonzero `η I₁²` and
nonzero `L`, the intensity vanishes exactly when the phase variable is a
nonzero integer multiple of `π`:
`SHG.shgIntensity η I1 L dk = 0 ↔ ∃ m : ℤ, m ≠ 0, dk * L / 2 = m π`.
The `L = 0` point is excluded because the intensity vanishes there for every
mismatch while no nonzero integer multiple of `π` equals zero. -/
theorem shg_zero_iff (η I1 dk L : ℝ)
    (hdk : dk ≠ 0) (hη : η ≠ 0) (hI1 : I1 ≠ 0) (hL : L ≠ 0) :
    SHG.shgIntensity η I1 L dk = 0 ↔ SHG.PhaseMismatchZero dk L := by
  constructor
  · intro h
    have hfac : η * I1 ^ 2 * L ^ 2 * (Real.sinc (dk * L / 2)) ^ 2 = 0 := h
    have hpre : η * I1 ^ 2 * L ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hη (pow_ne_zero 2 hI1)) (pow_ne_zero 2 hL)
    have hsinc : Real.sinc (dk * L / 2) = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact absurd h1 hpre
      · exact sq_eq_zero_iff.mp h2
    have hx : dk * L / 2 ≠ 0 := by
      intro hx0
      rw [hx0, Real.sinc_zero] at hsinc
      norm_num at hsinc
    rw [Real.sinc_of_ne_zero hx] at hsinc
    have hsin : Real.sin (dk * L / 2) = 0 := by
      rcases div_eq_zero_iff.mp hsinc with h1 | h2
      · exact h1
      · exact absurd h2 hx
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨m, ?_, hm.symm⟩
    intro hm0
    rw [hm0] at hm
    simp at hm
    exact hx hm.symm
  · rintro ⟨m, hm, hLzero⟩
    exact SHG.shgIntensity_zero_of_phaseMismatchZero η I1 dk L hdk ⟨m, hm, hLzero⟩

/-! ### The bridge gap and its zero condition -/

/-- The squared bridge gap is four times the sum of the squared detuning and
coupling values. -/
theorem gapAt_sq_eq (B : CandidateBridge) (L : ℝ) :
    B.gapAt L ^ 2 = 4 * ((B.detuningAt L) ^ 2 + (B.couplingAt L) ^ 2) := by
  simp [CandidateBridge.gapAt, splittingGap_sq]

/-- The bridge gap vanishes exactly when both polynomial bridge coordinates
vanish. -/
theorem gapAt_eq_zero_iff (B : CandidateBridge) (L : ℝ) :
    B.gapAt L = 0 ↔ B.detuningAt L = 0 ∧ B.couplingAt L = 0 := by
  constructor
  · intro h
    have hsq : B.gapAt L ^ 2 = 0 := by rw [h]; ring
    rw [gapAt_sq_eq] at hsq
    have hx : (B.detuningAt L) ^ 2 = 0 := by
      nlinarith [sq_nonneg (B.detuningAt L), sq_nonneg (B.couplingAt L)]
    have hy : (B.couplingAt L) ^ 2 = 0 := by
      nlinarith [sq_nonneg (B.detuningAt L), sq_nonneg (B.couplingAt L)]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩
  · rintro ⟨hx, hy⟩
    simp [CandidateBridge.gapAt, hx, hy, CI.splittingGap]

/-! ### No proportional polynomial bridge -/

/-- **Key no-go lemma.**  If a polynomial bridge makes the CI gap squared
proportional to the SHG intensity of TH-000103 at every propagation length,
then the proportionality scale is zero.

Proof idea: the SHG intensity has infinitely many zeros
`L_m = 2(m+1)π/Δk` (`m : ℕ`).  At those points the squared bridge gap
vanishes, so the polynomial `(detuning)^2 + (coupling)^2` has infinitely many
roots and is identically zero.  Hence the bridge gap vanishes for every `L`,
and the proportionality would force the SHG intensity to vanish identically,
contradicting its nonzero value `4 η I₁² / Δk²` at `L = π/Δk`. -/
theorem bridge_scale_zero_of_infinite
    (B : CandidateBridge) (η I1 dk : ℝ)
    (hdk : dk ≠ 0) (hη : η ≠ 0) (hI1 : I1 ≠ 0)
    (hprop : ProportionalIdentification B η I1 dk) :
    B.scale = 0 := by
  let q : Polynomial ℝ := B.detuning ^ 2 + B.coupling ^ 2
  have hq_eval : ∀ L : ℝ, q.eval L =
      (B.detuningAt L) ^ 2 + (B.couplingAt L) ^ 2 := by
    intro L
    simp [q, CandidateBridge.detuningAt, CandidateBridge.couplingAt]
  have hroot : Set.Infinite {L : ℝ | q.IsRoot L} := by
    apply Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => 2 * ((m : ℝ) + 1) * Real.pi / dk)
    · intro m n hmn
      have h1 : ((m : ℝ) + 1) = ((n : ℝ) + 1) := by
        field_simp [hdk, Real.pi_ne_zero] at hmn
        nlinarith [Real.pi_pos]
      have h2 : (m : ℝ) = (n : ℝ) := by linarith
      exact Nat.cast_injective h2
    · intro m
      have hm : ((m : ℤ) + 1) ≠ 0 := by omega
      have hL : SHG.shgIntensity η I1 (2 * ((m : ℝ) + 1) * Real.pi / dk) dk = 0 := by
        apply SHG.shgIntensity_zero_of_phaseMismatchZero η I1 dk _ hdk
        refine ⟨(m : ℤ) + 1, hm, ?_⟩
        push_cast
        field_simp [hdk]
      change q.eval (2 * ((m : ℝ) + 1) * Real.pi / dk) = 0
      rw [hq_eval]
      have hprop' := hprop (2 * ((m : ℝ) + 1) * Real.pi / dk)
      rw [hL, mul_zero] at hprop'
      rw [gapAt_sq_eq] at hprop'
      have hx : (B.detuningAt (2 * ((m : ℝ) + 1) * Real.pi / dk)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (B.detuningAt (2 * ((m : ℝ) + 1) * Real.pi / dk)),
          sq_nonneg (B.couplingAt (2 * ((m : ℝ) + 1) * Real.pi / dk))]
      have hy : (B.couplingAt (2 * ((m : ℝ) + 1) * Real.pi / dk)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (B.detuningAt (2 * ((m : ℝ) + 1) * Real.pi / dk)),
          sq_nonneg (B.couplingAt (2 * ((m : ℝ) + 1) * Real.pi / dk))]
      rw [sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy]
      norm_num
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hroot
  have hgap_all : ∀ L : ℝ, B.gapAt L = 0 := by
    intro L
    have hqL : q.eval L = 0 := by rw [hq0]; simp
    rw [gapAt_eq_zero_iff]
    constructor
    · have hsum : (B.detuningAt L) ^ 2 + (B.couplingAt L) ^ 2 = 0 := by
        rw [← hq_eval L]; exact hqL
      nlinarith [sq_nonneg (B.detuningAt L), sq_nonneg (B.couplingAt L)]
    · have hsum : (B.detuningAt L) ^ 2 + (B.couplingAt L) ^ 2 = 0 := by
        rw [← hq_eval L]; exact hqL
      nlinarith [sq_nonneg (B.detuningAt L), sq_nonneg (B.couplingAt L)]
  have hquarter := hprop (Real.pi / dk)
  rw [hgap_all (Real.pi / dk), zero_pow (by norm_num)] at hquarter
  have hI2ne := shg_quarter_period_ne_zero η I1 dk hdk hη hI1
  rcases mul_eq_zero.mp hquarter.symm with h | h
  · exact h
  · exact absurd h hI2ne

/-- **No proportional polynomial bridge.**  For nonzero `Δk`, `η` and `I₁`,
no polynomial bridge with nonzero scale can make the CI gap squared
proportional to the SHG intensity at every propagation length. -/
theorem no_proportional_bridge
    (B : CandidateBridge) (η I1 dk : ℝ)
    (hdk : dk ≠ 0) (hη : η ≠ 0) (hI1 : I1 ≠ 0) :
    ¬ BridgePremise B η I1 dk := by
  rintro ⟨hscale, hprop⟩
  exact hscale (bridge_scale_zero_of_infinite B η I1 dk hdk hη hI1 hprop)

/-! ### No zero-locus alignment polynomial bridge -/

/-- **No zero-locus alignment.**  For nonzero `Δk`, `η` and `I₁`, no
polynomial bridge can make the CI degeneracy locus coincide with the SHG
zero-conversion locus at every propagation length.

Proof idea: the SHG zero lattice gives infinitely many points where the
bridge gap vanishes; the polynomial `(detuning)^2 + (coupling)^2` is then
identically zero, so the bridge gap vanishes everywhere; but the SHG
intensity is nonzero at `L = π/Δk`. -/
theorem zero_locus_bridge_false
    (B : CandidateBridge) (η I1 dk : ℝ)
    (hdk : dk ≠ 0) (hη : η ≠ 0) (hI1 : I1 ≠ 0)
    (h : ZeroLocusIdentification B η I1 dk) :
    False := by
  let q : Polynomial ℝ := B.detuning ^ 2 + B.coupling ^ 2
  have hq_eval : ∀ L : ℝ, q.eval L =
      (B.detuningAt L) ^ 2 + (B.couplingAt L) ^ 2 := by
    intro L
    simp [q, CandidateBridge.detuningAt, CandidateBridge.couplingAt]
  have hroot : Set.Infinite {L : ℝ | q.IsRoot L} := by
    apply Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => 2 * ((m : ℝ) + 1) * Real.pi / dk)
    · intro m n hmn
      have h1 : ((m : ℝ) + 1) = ((n : ℝ) + 1) := by
        field_simp [hdk, Real.pi_ne_zero] at hmn
        nlinarith [Real.pi_pos]
      have h2 : (m : ℝ) = (n : ℝ) := by linarith
      exact Nat.cast_injective h2
    · intro m
      have hm : ((m : ℤ) + 1) ≠ 0 := by omega
      have hL : SHG.shgIntensity η I1 (2 * ((m : ℝ) + 1) * Real.pi / dk) dk = 0 := by
        apply SHG.shgIntensity_zero_of_phaseMismatchZero η I1 dk _ hdk
        refine ⟨(m : ℤ) + 1, hm, ?_⟩
        push_cast
        field_simp [hdk]
      have hgap : B.gapAt (2 * ((m : ℝ) + 1) * Real.pi / dk) = 0 :=
        (h (2 * ((m : ℝ) + 1) * Real.pi / dk)).mpr hL
      change q.eval (2 * ((m : ℝ) + 1) * Real.pi / dk) = 0
      rw [hq_eval]
      rw [gapAt_eq_zero_iff] at hgap
      rw [hgap.1, hgap.2]
      norm_num
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hroot
  have hgap_all : ∀ L : ℝ, B.gapAt L = 0 := by
    intro L
    have hqL : q.eval L = 0 := by rw [hq0]; simp
    rw [gapAt_eq_zero_iff]
    constructor
    · have hsum : (B.detuningAt L) ^ 2 + (B.couplingAt L) ^ 2 = 0 := by
        rw [← hq_eval L]; exact hqL
      nlinarith [sq_nonneg (B.detuningAt L), sq_nonneg (B.couplingAt L)]
    · have hsum : (B.detuningAt L) ^ 2 + (B.couplingAt L) ^ 2 = 0 := by
        rw [← hq_eval L]; exact hqL
      nlinarith [sq_nonneg (B.detuningAt L), sq_nonneg (B.couplingAt L)]
  have hI2zero : SHG.shgIntensity η I1 (Real.pi / dk) dk = 0 :=
    (h (Real.pi / dk)).mp (hgap_all (Real.pi / dk))
  exact shg_quarter_period_ne_zero η I1 dk hdk hη hI1 hI2zero

/-- **No zero-locus alignment polynomial bridge.** -/
theorem no_zero_locus_bridge
    (B : CandidateBridge) (η I1 dk : ℝ)
    (hdk : dk ≠ 0) (hη : η ≠ 0) (hI1 : I1 ≠ 0) :
    ¬ ZeroLocusIdentification B η I1 dk :=
  fun h => zero_locus_bridge_false B η I1 dk hdk hη hI1 h

/-! ### Nonempty concrete witnesses -/

/-- The CI model is degenerate at the origin: `CI.gap 0 0 0 = 0`. -/
theorem left_degenerate_witness : CI.gap 0 0 0 = 0 := by
  rw [CI.gap_eq_sqrt]
  norm_num

/-- The CI model is nondegenerate with unit coupling:
`CI.gap 0 1 0 = 2`. -/
theorem left_nonzero_witness : CI.gap 0 1 0 = 2 := by
  rw [CI.gap_eq_sqrt]
  have h : ((0 : ℝ) - 0) ^ 2 + 4 * 1 ^ 2 = (2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Phase-matched SHG is nonzero and equal to `36` at `η = 1`, `I₁ = 2`,
`L = 3`, `Δk = 0`. -/
theorem right_phase_matched_witness : SHG.shgIntensity 1 2 3 0 = 36 := by
  rw [SHG.shgIntensity_matched]
  norm_num

/-- The SHG intensity vanishes at the mismatch zero `Δk = 2`, `L = π`
(the `m = 1` point of the sinc zero lattice). -/
theorem right_mismatch_zero_witness : SHG.shgIntensity 1 2 Real.pi 2 = 0 := by
  apply SHG.shgIntensity_zero_of_phaseMismatchZero 1 2 2 Real.pi (by norm_num)
  exact ⟨1, by norm_num, by ring⟩

end ChemRelation
