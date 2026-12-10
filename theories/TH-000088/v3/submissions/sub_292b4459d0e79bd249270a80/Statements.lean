import Definitions
import Proofs

/-!
# Thomas–Reiche–Kuhn oscillator-strength sum rule: statements

Card-facing restatements of theory card `TH-000088`, one `card_*` theorem per
sentence of the card.
-/

namespace TRK

namespace Card

/-- Card: `⟨n|[x̂,[Ĥ,x̂]]|n⟩ = ℏ²/mₑ` — the diagonal double commutator, computed from
the commutator entries in the energy eigenbasis, is twice the sum-rule kernel. -/
theorem card_double_commutator {E : Fin N → ℝ} {x : Fin N → Fin N → ℝ} {n : Fin N}
    (hx : HermitianElements x) :
    (∑ k, (x n k * ((E k - E n) * x k n) - ((E n - E k) * x n k) * x k n))
      = 2 * dipoleWeight E x n :=
  double_commutator_diag_eq E x n hx

/-- Card: summing `f k n = 2mₑ ω_kn |⟨k|x̂|n⟩|²/ℏ` over every final state `k`,
including those below `n`, gives one. -/
theorem card_trk_sum_rule {me hbarSq : ℝ} {E : Fin N → ℝ} {x : Fin N → Fin N → ℝ}
    {n : Fin N} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (hcanon : CanonicalCommutator me hbarSq E x n) :
    trkSum me hbarSq E x n = 1 :=
  trk_sum_rule E x n hme hh hcanon

/-- Card: for `N` independent electrons the corresponding one-coordinate sum is `N`. -/
theorem card_trk_total_independent {N : ℕ} {me hbarSq : ℝ} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    {E : Fin N → Fin N → ℝ} {x : Fin N → Fin N → Fin N → ℝ} {n : Fin N}
    (hcanon : ∀ i, CanonicalCommutator me hbarSq (E i) (x i) n) :
    ∑ i, trkSum me hbarSq (E i) (x i) n = (N : ℝ) :=
  trk_total_independent me hbarSq hme hh E x n hcanon

/-- Card: for an isotropic three-dimensional one-electron system the summed vector
oscillator strength is `3`. -/
theorem card_trk_isotropic_3d {me hbarSq : ℝ} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    {E : Fin 3 → Fin 3 → ℝ} {x : Fin 3 → Fin 3 → Fin 3 → ℝ} {n : Fin 3}
    (hcanon : ∀ d, CanonicalCommutator me hbarSq (E d) (x d) n) :
    ∑ d, trkSum me hbarSq (E d) (x d) n = 3 :=
  trk_isotropic_3d me hbarSq hme hh E x n hcanon

end Card

end TRK
