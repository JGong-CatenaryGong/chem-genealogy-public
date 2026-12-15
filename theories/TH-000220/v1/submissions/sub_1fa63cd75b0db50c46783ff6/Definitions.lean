import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace VPT2

noncomputable section

/-- Modes of a molecule with `N` vibrational degrees of freedom. -/
abbrev Mode (N : ℕ) := Fin N

/-- Unordered mode pairs, represented by ordered pairs `(r,s)` with `r ≤ s`.
This is the indexing set of the double sum in Eq. (25) of the Theory Card. -/
def orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≤ p.2)

/-- A quartic-force-field VPT2 model in dimensionless normal coordinates.

`omega r` is the harmonic wavenumber of mode `r`; `phi3` and `phi4` are cubic
and quartic force constants; `Be` and `zeta` are the equilibrium rotational
constants and Coriolis constants of the asymmetric-top VPT2 equations; and
`G0` collects all quantum-number-independent contributions.  All energy-like
quantities are numerical values in cm⁻¹, following the review's convention. -/
structure VPT2Model (N : ℕ) where
  omega : Fin N → ℝ
  phi3 : Fin N → Fin N → Fin N → ℝ
  phi4 : Fin N → Fin N → Fin N → Fin N → ℝ
  Be : Fin 3 → ℝ
  zeta : Fin 3 → Fin N → Fin N → ℝ
  G0 : ℝ
  /-- Permutation symmetry of the cubic force constants used in Eq. (24). -/
  phi3_swap : ∀ r s t, phi3 r s t = phi3 s r t
  /-- Exchange symmetry `φ_rrss = φ_ssrr` of the semidiagonal quartic constants. -/
  phi4_rrss_swap : ∀ r s, phi4 r r s s = phi4 s s r r
  /-- Antisymmetry `ζ_{sr} = -ζ_{rs}` of the Coriolis constants. -/
  zeta_swap : ∀ τ r s, zeta τ s r = - zeta τ r s
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "G(v), ω_r, χ_rs, φ"
    unit := "cm^-1"
    reference := "asymmetric-top vibrational VPT2 energy at J = 0; G0 is the quantum-number-independent offset"
  }

/-- Diagonal anharmonicity constant `χ_rr` from Eq. (23) of the cited review:
`χ_rr = φ_rrrr/16 - (1/32) Σ_s φ_rrs² (1/(2ω_r+ω_s) + 4/ω_s - 1/(2ω_r-ω_s))`. -/
def chiDiag {N : ℕ} (M : VPT2Model N) (r : Fin N) : ℝ :=
  (1 / 16) * M.phi4 r r r r
    - (1 / 32) * ∑ s : Fin N,
        (M.phi3 r r s) ^ 2 *
          (1 / (2 * M.omega r + M.omega s) + 4 / M.omega s -
            1 / (2 * M.omega r - M.omega s))

/-- Off-diagonal anharmonicity constant `χ_rs` (`r ≠ s`) from Eq. (24) of the cited review. -/
def chiOff {N : ℕ} (M : VPT2Model N) (r s : Fin N) : ℝ :=
  (1 / 4) * M.phi4 r r s s
    - (1 / 4) * ∑ t : Fin N, (M.phi3 r r t * M.phi3 s s t) / M.omega t
    - (1 / 8) * ∑ t : Fin N,
        (M.phi3 r s t) ^ 2 *
          (1 / (M.omega r + M.omega s + M.omega t)
            + 1 / (M.omega r - M.omega s + M.omega t)
            + 1 / (-M.omega r + M.omega s + M.omega t)
            - 1 / (M.omega r + M.omega s - M.omega t))
    + ∑ τ : Fin 3,
        M.Be τ * (M.zeta τ r s) ^ 2 *
          (M.omega r / M.omega s + M.omega s / M.omega r)

/-- The full anharmonicity matrix, using Eq. (23) on the diagonal and Eq. (24)
off the diagonal. -/
def chi {N : ℕ} (M : VPT2Model N) (r s : Fin N) : ℝ :=
  if r = s then chiDiag M r else chiOff M r s

/-- Symmetry of the off-diagonal anharmonicity constants, using the standard
permutation symmetries of the force constants and the squared Coriolis term. -/
theorem chiOff_symm {N : ℕ} (M : VPT2Model N) (r s : Fin N) :
    chiOff M r s = chiOff M s r := by
  unfold chiOff
  rw [M.phi4_rrss_swap r s]
  have h1 : (∑ t : Fin N, (M.phi3 r r t * M.phi3 s s t) / M.omega t) =
      (∑ t : Fin N, (M.phi3 s s t * M.phi3 r r t) / M.omega t) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm (M.phi3 r r t) (M.phi3 s s t)]
  have h2 : (∑ t : Fin N,
        (M.phi3 r s t) ^ 2 *
          (1 / (M.omega r + M.omega s + M.omega t)
            + 1 / (M.omega r - M.omega s + M.omega t)
            + 1 / (-M.omega r + M.omega s + M.omega t)
            - 1 / (M.omega r + M.omega s - M.omega t))) =
      (∑ t : Fin N,
        (M.phi3 s r t) ^ 2 *
          (1 / (M.omega s + M.omega r + M.omega t)
            + 1 / (M.omega s - M.omega r + M.omega t)
            + 1 / (-M.omega s + M.omega r + M.omega t)
            - 1 / (M.omega s + M.omega r - M.omega t))) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [M.phi3_swap r s t]
    ring
  have h3 : (∑ τ : Fin 3,
        M.Be τ * (M.zeta τ r s) ^ 2 *
          (M.omega r / M.omega s + M.omega s / M.omega r)) =
      (∑ τ : Fin 3,
        M.Be τ * (M.zeta τ s r) ^ 2 *
          (M.omega s / M.omega r + M.omega r / M.omega s)) := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [M.zeta_swap τ r s, neg_sq]
    ring
  rw [h1, h2, h3]

/-- The anharmonicity matrix is symmetric. -/
theorem chi_symm {N : ℕ} (M : VPT2Model N) (r s : Fin N) :
    chi M r s = chi M s r := by
  by_cases h : r = s
  · subst h; rfl
  · have h' : s ≠ r := Ne.symm h
    simp [chi, h, h', chiOff_symm]

/-- The compact second-order vibrational energy of Eq. (25):
`G(v) = G0 + Σ_r ω_r (v_r + 1/2) + Σ_{s ≥ r} χ_rs (v_r + 1/2)(v_s + 1/2)`. -/
def vpt2Energy {N : ℕ} (M : VPT2Model N) (v : Fin N → ℕ) : ℝ :=
  M.G0
    + ∑ r : Fin N, M.omega r * ((v r : ℝ) + (1 / 2))
    + ∑ p ∈ orderedPairs N,
        chi M p.1 p.2 * ((v p.1 : ℝ) + (1 / 2)) * ((v p.2 : ℝ) + (1 / 2))

/-- The vibrational ground state `v = 0`. -/
def groundState (N : ℕ) : Fin N → ℕ := fun _ => 0

/-- The zero-point vibrational energy `G(0)`. -/
def zeroPointEnergy {N : ℕ} (M : VPT2Model N) : ℝ :=
  vpt2Energy M (groundState N)

/-- The harmonic part of the zero-point energy. -/
def harmonicZeroPoint {N : ℕ} (M : VPT2Model N) : ℝ :=
  ∑ r : Fin N, M.omega r / 2

/-- The anharmonic part of the zero-point energy. -/
def anharmonicZeroPoint {N : ℕ} (M : VPT2Model N) : ℝ :=
  ∑ p ∈ orderedPairs N, chi M p.1 p.2 / 4

/-- Nonzero-denominator condition for the VPT2 formulas.  It collects every
denominator appearing in Eqs. (23)–(24): `ω_s`, `2ω_r ± ω_s`,
`ω_r ± ω_s ± ω_t`, and the Coriolis ratios `ω_r/ω_s`. -/
def Regular {N : ℕ} (M : VPT2Model N) : Prop :=
  (∀ r : Fin N, M.omega r ≠ 0) ∧
  (∀ r s : Fin N,
      (2 * M.omega r + M.omega s) ≠ 0 ∧ (2 * M.omega r - M.omega s) ≠ 0) ∧
  (∀ r s t : Fin N,
      (M.omega r + M.omega s + M.omega t) ≠ 0 ∧
      (M.omega r - M.omega s + M.omega t) ≠ 0 ∧
      (-M.omega r + M.omega s + M.omega t) ≠ 0 ∧
      (M.omega r + M.omega s - M.omega t) ≠ 0)

/-- A two-mode test model with a Fermi resonance `ω_1 = 2ω_0`, used to
witness that the nonresonance predicate `Regular` is not vacuous. -/
def resonantModel : VPT2Model 2 where
  omega := fun i => if i = 0 then 1 else 2
  phi3 := fun r s t => if r = 0 ∧ s = 0 ∧ t = 1 then 1 else 0
  phi4 _ _ _ _ := 0
  Be _ := 0
  zeta _ _ _ := 0
  G0 := 0
  phi3_swap := by
    intro r s t
    simp [and_left_comm]
  phi4_rrss_swap := by intro r s; rfl
  zeta_swap := by intro τ r s; rfl

/-- A one-mode test model with unit harmonic wavenumber, vanishing cubic
force constants, vanishing rotational terms, and quartic constant `a`.
It is used only to exhibit the sign behaviour of the anharmonic zero-point
correction; it is not a claim that such a force field is physically realistic. -/
def oneModeModel (a : ℝ) : VPT2Model 1 where
  omega _ := 1
  phi3 _ _ _ := 0
  phi4 _ _ _ _ := a
  Be _ := 0
  zeta _ _ _ := 0
  G0 := 0
  phi3_swap := by intro r s t; rfl
  phi4_rrss_swap := by intro r s; rfl
  zeta_swap := by intro τ r s; rfl

end

end VPT2

