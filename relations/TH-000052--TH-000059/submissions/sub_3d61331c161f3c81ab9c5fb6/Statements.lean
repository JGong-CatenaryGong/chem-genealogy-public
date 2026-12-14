/-
  Relation artifact — main declaration, boundary lemmas and concrete witness.

  Main declaration: `ChemRelation.Result` (a conditional composition of the
  left theory's orthonormality premise with the right theory's density-matrix
  machinery, through the explicit LCAO bridge of `Definitions.lean`).

  Boundary / exclusion lemmas (`ChemRelation.normalized_not_orthonormal`,
  `ChemRelation.trace_with_weaker_premise`, `ChemRelation.pauli_blindness`)
  record where the relation stops: the right theory's normalisation premise is
  strictly weaker than the left theory's orthonormality premise, and the
  right density formula is blind to the Pauli exclusion that the left
  determinant enforces.

  Concrete non-empty witness: `ChemRelation.witness_orthonormal`,
  `ChemRelation.witness_composition`, and the left-side spin-doubled
  determinant `ChemRelation.witness_sd_wave_nonzero`.
-/
import Proofs
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace ChemRelation

open scoped BigOperators

/-- **Main result: conditional composition.**

Let `χ : Fin n → R → ℂ` be the right theory's finite basis, `C` the occupied
LCAO coefficients, `S` the overlap matrix, `hconv` the right theory's explicit
convention structure (bridge B2) and `hOrth` the bridge premise B1
(orthonormal occupied orbitals in the overlap metric — the LCAO form of the
left theory's premise gap G1).  Then:

1. the right theory's normalisation premise `CSDM.OrbitalsNormalized` holds
   (premise transport, left G1 → right A5);
2. the left-shaped orthonormality premise B2 (`∀ i j, ∫ φ*_i φ_j = δ_ij`,
   written with the right theory's own integral) holds;
3. the right theory's main theorem `CSDM.closed_shell_trace_identity` applies:
   `∫ρ = ∑_{μν}P_{μν}S_{νμ}`;
4. that trace equals `2m`, the closed-shell electron count `N = 2m`;
5. the density is `2∑_i |φ_i|²`, the closed-shell one-body density expression
   of the doubly occupied LCAO orbitals;
6. `P = P†`.

Every premise of the composition is an explicit argument: nothing about
spin, Fock-matrix construction, self-consistency or basis completeness is
smuggled in. -/
theorem Result {R : Type} {n m : ℕ}
    (χ : Fin n → R → ℂ) (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : CSDM.DensityConventions χ S) (hOrth : OrbitalsOrthonormal C S) :
    CSDM.OrbitalsNormalized C S ∧
    IntegralOverlapDelta χ C S hconv ∧
    (hconv.integral (CSDM.densityFunction χ (CSDM.densityMatrix C)) =
        (∑ μ : Fin n, ∑ ν : Fin n, CSDM.densityMatrix C μ ν * S ν μ)) ∧
    ((∑ μ : Fin n, ∑ ν : Fin n, CSDM.densityMatrix C μ ν * S ν μ) = (2 * m : ℂ)) ∧
    (∀ r : R, CSDM.densityFunction χ (CSDM.densityMatrix C) r =
        2 * ∑ i : Fin m, star (lcaoOrbital χ C i r) * lcaoOrbital χ C i r) ∧
    CSDM.IsHermitian (CSDM.densityMatrix C) := by
  refine ⟨orthonormal_implies_normalized C S hOrth,
    (orthonormal_iff_integral_delta χ C S hconv).mp hOrth, ?_, ?_, ?_,
    CSDM.density_matrix_hermitian_statement C⟩
  · exact (integral_density_eq_two_mul_occ χ C S hconv hOrth).1
  · exact (integral_density_eq_two_mul_occ χ C S hconv hOrth).2
  · intro r
    exact densityFunction_eq_closedShell_sum χ C r

/-- **Electron-count bridge (B4).**  Under the closed-shell doubling `N = 2m`,
the right theory's trace identity counts the same `N` spin-orbitals that the
left theory's Slater determinant is built from. -/
theorem trace_eq_electron_count {R : Type} {n m N : ℕ}
    (χ : Fin n → R → ℂ) (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : CSDM.DensityConventions χ S) (hOrth : OrbitalsOrthonormal C S)
    (hN : N = 2 * m) :
    (∑ μ : Fin n, ∑ ν : Fin n, CSDM.densityMatrix C μ ν * S ν μ) = (N : ℂ) := by
  subst hN
  have h2 := (integral_density_eq_two_mul_occ χ C S hconv hOrth).2
  rw [h2]
  push_cast
  ring

/-! ## Compatibility boundary: the right premise is strictly weaker -/

/-- Coefficient matrix of the boundary example: two orthonormal *unit vectors*
in coefficient space (the `2 × 2` identity). -/
noncomputable def overlapC : Fin 2 → Fin 2 → ℂ := fun μ i => if μ = i then 1 else 0

/-- Overlap matrix of the boundary example: the all-ones matrix (a degenerate,
non-orthogonal "real basis" overlap). -/
noncomputable def allOnesS : Fin 2 → Fin 2 → ℂ := fun _ _ => 1

/-- **Boundary lemma.**  The right theory's normalisation premise
`CSDM.OrbitalsNormalized` holds for data where the left-shaped orthonormality
premise B1 fails: `c_0† S c_1 = S_{01} = 1 ≠ 0`.  Hence premise transport is
one-directional (`G1 ⇒ A5`), not an equivalence. -/
theorem normalized_not_orthonormal :
    CSDM.OrbitalsNormalized overlapC allOnesS ∧
      ¬ OrbitalsOrthonormal overlapC allOnesS := by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [CSDM.OrbitalsNormalized, overlapC, allOnesS, Fin.sum_univ_two,
        Complex.conj_ofNat]
  · intro h
    have h01 := h 0 1
    norm_num [orbitalGram, overlapC, allOnesS, Fin.sum_univ_two,
      Complex.conj_ofNat] at h01

/-- **Boundary lemma.**  On the same data the right theory's trace identity
still gives `Tr(PS) = 4 = 2m`, although the occupied orbitals are not
orthonormal (so the left theory's normalisation theorem would not apply).
The right theory's premise is therefore strictly weaker than the left's. -/
theorem trace_with_weaker_premise :
    (∑ μ : Fin 2, ∑ ν : Fin 2, CSDM.densityMatrix overlapC μ ν * allOnesS ν μ) =
      (4 : ℂ) := by
  norm_num [CSDM.densityMatrix, overlapC, allOnesS, Fin.sum_univ_two,
    Complex.conj_ofNat]

/-! ## Pauli exclusion: what the density-matrix formula does not see -/

/-- Coincident spin-orbitals on the two-point spin space: both entries of the
"closed-shell pair" are the same function, which is the Pauli-forbidden
configuration. -/
noncomputable def witnessCoincident : Fin 2 → (Unit × Bool) → ℂ := fun _ _ => 1

/-- The spin-doubled spin-orbital family of the closed-shell determinant:
orbital `0` carries spin `true`, orbital `1` carries spin `false`. -/
noncomputable def witnessSpinOrbital : Fin 2 → (Unit × Bool) → ℂ :=
  fun k x => if x.2 = decide (k = 0) then 1 else 0

/-- One coordinate per electron, with opposite spins. -/
noncomputable def witnessCoord : Fin 2 → Unit × Bool :=
  fun k => ((), decide (k = 0))

/-- **Boundary lemma (Pauli blindness).**  The left determinant vanishes for
coincident spin-orbitals (the left theory's `SD.exclusion`), while the right
theory's density function built from the same closed-shell data is the
nonzero number `2`.  The right density-matrix formula therefore does not by
itself enforce antisymmetry: the closed-shell factor `2` is admissible only
under the spin-distinct doubling certified by the left theory. -/
theorem pauli_blindness :
    (∀ {N : ℕ} {X : Type*} (ψ : Fin N → X → ℂ) (x : Fin N → X) (i j : Fin N),
        i ≠ j → ψ i = ψ j → SD.wave ψ x = 0) ∧
      CSDM.densityFunction witnessBasis (CSDM.densityMatrix witnessC) () = (2 : ℂ) := by
  refine ⟨?_, ?_⟩
  · intro N X ψ x i j hij heq
    exact SD.exclusion ψ x i j hij heq
  · norm_num [CSDM.densityFunction, CSDM.densityMatrix, witnessBasis, witnessC,
      Fin.sum_univ_one, Complex.conj_ofNat]

/-! ## Concrete non-empty witness -/

/-- The witness data satisfy bridge B1 (`c†Sc = 1`). -/
theorem witness_orthonormal : OrbitalsOrthonormal witnessC witnessS := by
  intro i j
  fin_cases i
  fin_cases j
  norm_num [orbitalGram, witnessC, witnessS, Fin.sum_univ_one,
    Complex.conj_ofNat]

/-- The main theorem instantiated on the concrete witness: normalisation
premise, integral `= 2`, and the closed-shell density decomposition. -/
theorem witness_composition :
    CSDM.OrbitalsNormalized witnessC witnessS ∧
    (witnessConventions.integral
        (CSDM.densityFunction witnessBasis (CSDM.densityMatrix witnessC)) =
      (∑ μ : Fin 1, ∑ ν : Fin 1,
        CSDM.densityMatrix witnessC μ ν * witnessS ν μ)) ∧
    ((∑ μ : Fin 1, ∑ ν : Fin 1,
        CSDM.densityMatrix witnessC μ ν * witnessS ν μ) = (2 * 1 : ℂ)) ∧
    (∀ r : Unit, CSDM.densityFunction witnessBasis (CSDM.densityMatrix witnessC) r =
      2 * ∑ i : Fin 1,
        star (lcaoOrbital witnessBasis witnessC i r) * lcaoOrbital witnessBasis witnessC i r) := by
  have h := Result witnessBasis witnessC witnessS witnessConventions witness_orthonormal
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Numeric witness: the trace is exactly `2 = N`, not a vacuous `0 = 0`. -/
theorem witness_trace_numeric :
    (∑ μ : Fin 1, ∑ ν : Fin 1,
        CSDM.densityMatrix witnessC μ ν * witnessS ν μ) = (2 : ℂ) := by
  norm_num [CSDM.densityMatrix, witnessC, witnessS, Fin.sum_univ_one,
    Complex.conj_ofNat]

/-- Numeric witness: the closed-shell density is the nonzero number `2`. -/
theorem witness_density_numeric :
    CSDM.densityFunction witnessBasis (CSDM.densityMatrix witnessC) () = (2 : ℂ) := by
  norm_num [CSDM.densityFunction, CSDM.densityMatrix, witnessBasis, witnessC,
    Fin.sum_univ_one, Complex.conj_ofNat]

/-- **Left-side witness.**  The spin-doubled closed-shell determinant is
nonvanishing: its orbital matrix is the identity, so `SD.wave = 1/√2`.  This is
the left-theory counterpart of the right density `2` above: the factor `2`
comes from two *distinct* spin-orbitals. -/
theorem witness_sd_wave_nonzero : SD.wave witnessSpinOrbital witnessCoord ≠ 0 := by
  have he : SD.orbitalMatrix witnessSpinOrbital witnessCoord = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SD.orbitalMatrix, witnessSpinOrbital, witnessCoord]
  simp [SD.wave, he]

/-- The coincident family is Pauli-forbidden: `SD.wave` vanishes identically,
while the corresponding right density is `2` (see `pauli_blindness`). -/
theorem witness_coincident_vanishes :
    SD.wave witnessCoincident witnessCoord = 0 := by
  have h := SD.exclusion witnessCoincident witnessCoord (0 : Fin 2) (1 : Fin 2)
    (by decide) (by funext x; rfl)
  exact h

/-- Two electrons in the same spatial orbital with opposite spins are *not*
coincident spin-orbitals, so `SD.exclusion` does not force the determinant to
vanish there (contrast `witness_coincident_vanishes`). -/
theorem witness_spin_pair_distinct :
    witnessSpinOrbital (0 : Fin 2) ≠ witnessSpinOrbital (1 : Fin 2) := by
  intro h
  have h1 := congrFun h ((), true)
  norm_num [witnessSpinOrbital] at h1

end ChemRelation
