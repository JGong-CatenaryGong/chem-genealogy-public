/-
  Main relation statement, boundary/exclusion lemmas, and a nonempty concrete witness.

  Relation: conditional composition.  The left sum rule (TH-000088) normalizes the
  spectral weights; the right ordering theorem (TH-000097) is then applied to the induced
  multiexponential model, producing the spectral Cauchy–Schwarz inequality.
-/
import Proofs

namespace ChemRelation

open TRK

/-- Main relation declaration.  Under the bridge premises (ground state, no coupling to
degenerate partners, canonical double commutator, positive `mₑ` and `ℏ²`) the following hold
simultaneously:

1. the left sum rule normalizes the total strength to `1`;
2. the induced right-side model has total amplitude `ℏ²/(2mₑ)`;
3. the right ordering theorem gives `τ_A ≤ τ_I` for that model;
4. consequently `(∑ x²)² ≤ (∑ ΔE x²)(∑ a τ²)`;
5. the induced first lifetime moment is the sum of squared matrix elements.
-/
def RelationStatement : Prop :=
  ∀ {N : ℕ} (me hbarSq : ℝ) (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N)
    (hme : 0 < me) (hh : 0 < hbarSq) (hgap : GroundStateGaps E n)
    (hnd : NondegenerateCoupling E x n) (hcanon : CanonicalCommutator me hbarSq E x n),
    TRK.trkSum me hbarSq E x n = 1 ∧
    (inducedModel E x n hgap hnd (dipoleWeight_pos_of_canonical hme hh hcanon)).totalAmplitude
        = hbarSq / (2 * me) ∧
    (inducedModel E x n hgap hnd (dipoleWeight_pos_of_canonical hme hh hcanon)).tauA
        ≤ (inducedModel E x n hgap hnd (dipoleWeight_pos_of_canonical hme hh hcanon)).tauI ∧
    (∑ k, x k n ^ 2) ^ 2 ≤ dipoleWeight E x n *
        (∑ k, spectralAmplitude E x n k * (spectralLifetime E n k) ^ 2) ∧
    (inducedModel E x n hgap hnd (dipoleWeight_pos_of_canonical hme hh hcanon)).firstMoment
        = ∑ k, x k n ^ 2

/-- Proof of the main relation declaration. -/
theorem Result : RelationStatement := by
  intro N me hbarSq E x n hme hh hgap hnd hcanon
  have hW : 0 < dipoleWeight E x n := dipoleWeight_pos_of_canonical hme hh hcanon
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact TRK.Card.card_trk_sum_rule (me := me) (hbarSq := hbarSq) (E := E) (x := x)
      (n := n) (ne_of_gt hme) (ne_of_gt hh) hcanon
  · rw [induced_totalAmplitude E x n hgap hnd hW]
    exact dipoleWeight_eq_of_canonical hcanon (ne_of_gt hme)
  · exact (inducedModel E x n hgap hnd hW).tauA_le_tauI
  · exact spectral_cauchy_schwarz hme hh hgap hnd hcanon
  · exact induced_firstMoment E x n hgap hnd hW

/-- Normalization bridge: the left sum rule is equivalent to the statement that the induced
right-side model has total amplitude `ℏ²/(2mₑ)`.  This is the definitional layer of the
composition; it is not used alone as evidence of a substantive relation. -/
theorem normalization_bridge_iff {N : ℕ} {me hbarSq : ℝ} {E : Fin N → ℝ}
    {x : Fin N → Fin N → ℝ} {n : Fin N} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (hgap : GroundStateGaps E n) (hnd : NondegenerateCoupling E x n)
    (hW : 0 < dipoleWeight E x n) :
    TRK.trkSum me hbarSq E x n = 1 ↔
      (inducedModel E x n hgap hnd hW).totalAmplitude = hbarSq / (2 * me) := by
  rw [TRK.trkSum_eq, induced_totalAmplitude E x n hgap hnd hW]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp at h ⊢
    linarith

/-! ## Boundary and exclusion lemmas -/

/-- Concrete two-level data with `n = 1` (an excited state): the "amplitude" assigned to the
lower state `0` is `(E 0 - E 1) * x 0 1 ^ 2 = -1`, so the nonnegative-amplitude hypothesis of
the right model fails.  This is exactly the point where `GroundStateGaps` is needed. -/
private def Eexc : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

private def xexc : Fin 2 → Fin 2 → ℝ := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

theorem exclusion_excited_state :
    ¬ GroundStateGaps Eexc 1 ∧ spectralAmplitude Eexc xexc 1 0 = -1 := by
  constructor
  · intro h
    have h0 := h 0
    simp [Eexc] at h0
    linarith
  · simp [spectralAmplitude, Eexc, xexc]

/-- Concrete diagonal-only data: every transition weight vanishes, so the sum-rule kernel is
zero and the induced model cannot be formed (`hA` fails).  The left artifact records the same
obstruction as `TRK.witness_truncated_fails`. -/
private def Ezero : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

private def xzero2 : Fin 2 → Fin 2 → ℝ := fun _ _ => 0

theorem exclusion_truncated_weight :
    dipoleWeight Ezero xzero2 0 = 0 ∧ ¬ (0 < dipoleWeight Ezero xzero2 0) := by
  constructor
  · unfold dipoleWeight
    simp [xzero2]
  · intro h
    rw [show dipoleWeight Ezero xzero2 0 = 0 from by unfold dipoleWeight; simp [xzero2]] at h
    exact lt_irrefl 0 h

/-! ## Nonempty concrete witness -/

/-- Energies of the three-level witness: `E = (0, 1, 4)`. -/
private def E3 : Fin 3 → ℝ := fun i => if i = 0 then 0 else if i = 1 then 1 else 4

/-- Symmetric position matrix of the three-level witness: `x 1 0 = x 0 1 = 2`,
`x 2 0 = x 0 2 = 1`, all other entries zero. -/
private def x3 : Fin 3 → Fin 3 → ℝ := fun i j =>
  if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 2
  else if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then 1
  else 0

theorem witness_gaps : GroundStateGaps E3 0 := by
  intro k
  fin_cases k <;> norm_num [E3]

theorem witness_nondegenerate : NondegenerateCoupling E3 x3 0 := by
  intro k hk
  fin_cases k <;> simp [E3, x3] at hk ⊢

theorem witness_canonical : CanonicalCommutator 1 16 E3 x3 0 := by
  unfold CanonicalCommutator doubleCommutatorDiag dipoleWeight
  simp [E3, x3, Fin.sum_univ_three]
  norm_num

/-- The concrete witness: the three-level system satisfies every hypothesis of the main
statement, saturates the left sum rule, and makes the composed inequality strict. -/
theorem witness_three_level :
    GroundStateGaps E3 0 ∧ NondegenerateCoupling E3 x3 0 ∧
    CanonicalCommutator 1 16 E3 x3 0 ∧ TRK.trkSum 1 16 E3 x3 0 = 1 ∧
    (∑ k, x3 k 0 ^ 2) ^ 2 < dipoleWeight E3 x3 0 *
      (∑ k, spectralAmplitude E3 x3 0 k * (spectralLifetime E3 0 k) ^ 2) := by
  refine ⟨witness_gaps, witness_nondegenerate, witness_canonical, ?_, ?_⟩
  · unfold TRK.trkSum TRK.oscillatorStrength
    simp [E3, x3, Fin.sum_univ_three]
    norm_num
  · unfold dipoleWeight spectralAmplitude spectralLifetime
    simp [E3, x3, Fin.sum_univ_three]
    norm_num

end ChemRelation
