/-
  Proofs for the conditional composition between TH-000001 (`BO`) and
  TH-000259 (`PDEN2`).

  Two cross-theory steps are proved here:

  * the ordered state pairs constrained by `BO.SingleSurface` at a geometry are
    the off-diagonal pairs of the truncated manifold, hence they are counted by
    the `PDEN2` counting functions (`constrainedPairs_card`,
    `constrainedStates_card`);
  * under bridge B1 the `PDEN2` normalization theorem applies at every nuclear
    geometry (`pairDensity_normalized_at`).

  No energy, gap or nonadiabaticity value is ever compared with a pair density.
-/
import Definitions
import Mathlib.Tactic.NormNum

namespace ChemRelation

noncomputable section

open MeasureTheory
open Classical

/-! ## Counting the state pairs constrained by the single-surface hypothesis -/

/-- Under B2 the constrained ordered state pairs are exactly the off-diagonal
pairs of the truncated manifold. -/
theorem constrainedPairs_eq_offDiag {G : Type*} {S : ℕ} (M : BO.Model G (Fin S))
    (R : G) (hB2 : relevanceBridge M) :
    constrainedPairs M R = Finset.univ.offDiag := by
  ext p
  simp only [constrainedPairs, Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨_, _, hne⟩
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hne.symm⟩
  · rintro ⟨_, _, hne⟩
    exact ⟨Finset.mem_univ _, (hB2 R p.1 p.2).mpr hne.symm, hne.symm⟩

/-- The ordered state pairs constrained at a geometry are counted by the `PDEN2`
ordered-pair count `N(N-1)` of the same manifold size. -/
theorem constrainedPairs_card {G : Type*} {S : ℕ} (M : BO.Model G (Fin S))
    (R : G) (hB2 : relevanceBridge M) :
    (constrainedPairs M R).card = PDEN2.orderedPairCount S := by
  rw [constrainedPairs_eq_offDiag M R hB2, Finset.offDiag_card, Finset.card_fin]
  unfold PDEN2.orderedPairCount
  rw [Nat.mul_sub, Nat.mul_one]

/-- The constrained pairs are twice the `PDEN2` unique-pair count. -/
theorem constrainedPairs_card_two_mul_unique {G : Type*} {S : ℕ}
    (M : BO.Model G (Fin S)) (R : G) (hB2 : relevanceBridge M) :
    (constrainedPairs M R).card = 2 * PDEN2.uniquePairCount S := by
  rw [constrainedPairs_card M R hB2, ← PDEN2.uniquePairCount_two_mul S]

/-- Under B2 the states constrained for a fixed selected state are exactly the
other states of the manifold. -/
theorem constrainedStates_eq_erase {G : Type*} {S : ℕ} (M : BO.Model G (Fin S))
    (R : G) (n : Fin S) (hB2 : relevanceBridge M) :
    constrainedStates M R n = Finset.univ.erase n := by
  ext m
  simp only [constrainedStates, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
    true_and, and_true]
  exact ⟨fun h => h.2, fun h => ⟨(hB2 R n m).mpr h, h⟩⟩

/-- Each selected state carries exactly `S - 1` gap and coupling constraints. -/
theorem constrainedStates_card {G : Type*} {S : ℕ} (M : BO.Model G (Fin S))
    (R : G) (n : Fin S) (hB2 : relevanceBridge M) :
    (constrainedStates M R n).card = S - 1 := by
  rw [constrainedStates_eq_erase M R n hB2, Finset.card_erase_of_mem (Finset.mem_univ n),
    Finset.card_fin]

/-- Summing the `S - 1` constraints of each of the `S` states reproduces the
`PDEN2` ordered-pair count `S(S-1)`. -/
theorem constrainedStates_mul_eq_orderedPairCount {G : Type*} {S : ℕ}
    (M : BO.Model G (Fin S)) (R : G) (n : Fin S) (hB2 : relevanceBridge M) :
    (constrainedStates M R n).card * S = PDEN2.orderedPairCount S := by
  rw [constrainedStates_card M R n hB2]
  unfold PDEN2.orderedPairCount
  exact Nat.mul_comm (S - 1) S

/-! ## Applying the `PDEN2` normalization at every clamped-nuclei geometry -/

/-- Under B1 the electron pair density of the clamped-nuclei wavefunction is
normalized to `N(N-1)` at every nuclear geometry. -/
theorem pairDensity_normalized_at {G X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (n : ℕ) (Ψ : G → (Fin (n + 2) → X) → ℂ)
    (hB1 : wavefunctionBridge μ n Ψ) (R : G) :
    pairDensityIntegral μ n (Ψ R) = (PDEN2.orderedPairCount (n + 2) : ℝ) :=
  PDEN2.pairDensity_integral_eq μ n (Ψ R) (hB1 R).1 (hB1 R).2.1 (hB1 R).2.2

/-- The pair density of the zero wavefunction vanishes identically. -/
theorem pairDensity_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (r1 r2 : X) : PDEN2.pairDensity μ n (fun _ => (0 : ℂ)) r1 r2 = 0 := by
  simp [PDEN2.pairDensity]

/-- The pair-density double integral of the zero wavefunction is `0`, which is
never the ordered-pair count of `N = n + 2` electrons. -/
theorem pairDensityIntegral_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) :
    pairDensityIntegral μ n (fun _ => (0 : ℂ)) = 0 := by
  simp [pairDensityIntegral, pairDensity_zero]

/-- The ordered-pair count of `N = n + 2` electrons is a positive real number. -/
theorem orderedPairCount_cast_pos (n : ℕ) :
    (0 : ℝ) < (PDEN2.orderedPairCount (n + 2) : ℝ) :=
  Nat.cast_pos.mpr (PDEN2.orderedPairCount_pos n)

/-! ## The conditional composition -/

/-- **Conditional composition.**  `BO.domain_mono` transports the single-surface
domain to the relaxed parameters; B1 lets `PDEN2.pairDensity_integral_eq` apply at
every geometry; B2 turns the constrained state pairs into the `PDEN2` ordered
pair count, so the number of constrained pairs equals the value of the
pair-density double integral. -/
theorem result {G X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (M : BO.Model G (Fin (n + 2))) (n0 : Fin (n + 2)) {ε tol ε' tol' : ℝ}
    (Ψ : G → (Fin (n + 2) → X) → ℂ)
    (hB1 : wavefunctionBridge μ n Ψ) (hB2 : relevanceBridge M)
    (h : BO.SingleSurface M n0 ε tol) (hp : 0 < ε') (hg : ε' ≤ ε) (ht : tol ≤ tol') :
    ResultStatement μ n M n0 ε' tol' Ψ := by
  refine ⟨BO.domain_mono h hp hg ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro R
    exact pairDensity_normalized_at μ n Ψ hB1 R
  · intro R
    exact constrainedPairs_card M R hB2
  · intro R
    rw [constrainedStates_card M R n0 hB2]
    omega
  · intro R
    rw [constrainedPairs_card M R hB2, pairDensity_normalized_at μ n Ψ hB1 R]
  · exact (PDEN2.uniquePairCount_two_mul (n + 2)).symm

end

end ChemRelation
