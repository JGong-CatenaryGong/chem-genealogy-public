import Definitions

/-!
# Basic lemmas for the Strickler–Berg relation (card `TH-000100`)

Sum manipulations for the band quadrature, positivity of the spectral average, and the
constant-transition-moment shape.
-/

namespace SB

open scoped BigOperators

/-! ## Definitional readings -/

/-- The card's displayed formula, definitionally: this is the shape in which the relation is
written in the theory card, recorded so that the mapping card-formula $\leftrightarrow$
`SB.sbRate` is explicit. -/
theorem sbRate_expanded (kappa n gl gu avgCubed integratedAbs : ℝ) :
    sbRate kappa n gl gu avgCubed integratedAbs =
      kappa * n ^ 2 * avgCubed⁻¹ * (gl / gu) * integratedAbs := rfl

/-- The band rate is the card's formula evaluated on the band's spectral average and band
integral (definitional reading of `SB.bandRate`). -/
theorem bandRate_expanded {N : ℕ} (kappa n gl gu : ℝ) (nu F eps : Fin N → ℝ) :
    bandRate kappa n gl gu nu F eps =
      kappa * n ^ 2 * (avgInvCube nu F)⁻¹ * (gl / gu) * integratedAbsorption eps := rfl

/-- The single-line spectral average is $\tilde\nu^{-3}$. -/
theorem singleLineAvg_eq (nut : ℝ) : singleLineAvg nut = (nut ^ 3)⁻¹ := rfl

/-! ## The integrated absorption of a constant-moment band -/

/-- Total band integral of a band whose `N` components each contribute `g`. -/
theorem integratedAbsorption_const {N : ℕ} (g : ℝ) :
    integratedAbsorption (fun _ : Fin N => g) = (N : ℝ) * g := by
  unfold integratedAbsorption
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## The constant-transition-moment shape -/

/-- The band total weight $\sum_j\tilde\nu_j^{3}$ of a nonempty band with positive wavenumbers is
positive. -/
theorem sum_cube_pos {N : ℕ} (hN : 0 < N) {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) :
    0 < ∑ j, (nu j) ^ 3 := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun j _ => by have := hnu j; positivity) Finset.univ_nonempty

/-- The constant-moment shape has strictly positive weights. -/
theorem constMomentShape_pos {N : ℕ} {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) (i : Fin N) :
    0 < constMomentShape nu i := by
  haveI : Nonempty (Fin N) := ⟨i⟩
  have hS : 0 < ∑ j, (nu j) ^ 3 :=
    Finset.sum_pos (fun j _ => by have := hnu j; positivity) Finset.univ_nonempty
  unfold constMomentShape
  have h := hnu i
  exact div_pos (by positivity) hS

/-- The constant-moment shape has nonnegative weights. -/
theorem constMomentShape_nonneg {N : ℕ} {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) (i : Fin N) :
    0 ≤ constMomentShape nu i :=
  le_of_lt (constMomentShape_pos hnu i)

/-- The constant-moment shape is normalized: its weights sum to one. -/
theorem constMomentShape_sum {N : ℕ} (hN : 0 < N) {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) :
    (∑ i, constMomentShape nu i) = 1 := by
  have hS : (∑ j, (nu j) ^ 3) ≠ 0 := ne_of_gt (sum_cube_pos hN hnu)
  unfold constMomentShape
  rw [← Finset.sum_div]
  exact div_self hS

/-- The numerator of the spectral average for the constant-moment shape:
$\sum_i F_i\tilde\nu_i^{-3}=N/\sum_j\tilde\nu_j^{3}$. -/
theorem sum_constMomentShape_div_cube {N : ℕ} (hN : 0 < N) {nu : Fin N → ℝ}
    (hnu : ∀ i, 0 < nu i) :
    (∑ i, constMomentShape nu i / (nu i) ^ 3) = (N : ℝ) / (∑ j, (nu j) ^ 3) := by
  have hS : (∑ j, (nu j) ^ 3) ≠ 0 := ne_of_gt (sum_cube_pos hN hnu)
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      constMomentShape nu i / (nu i) ^ 3 = 1 / (∑ j, (nu j) ^ 3) := by
    intro i _
    have hi : nu i ≠ 0 := ne_of_gt (hnu i)
    unfold constMomentShape
    field_simp
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The card's inverse-cube spectral average for the constant-moment shape evaluates to
$\langle\tilde\nu_f^{-3}\rangle_{Av}=N/\sum_j\tilde\nu_j^{3}$. -/
theorem avgInvCube_constMomentShape {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) :
    avgInvCube nu (constMomentShape nu) = (N : ℝ) / (∑ j, (nu j) ^ 3) := by
  unfold avgInvCube
  rw [sum_constMomentShape_div_cube hN hnu, constMomentShape_sum hN hnu]
  ring

/-- Reciprocating the spectral average of the constant-moment shape gives
$\sum_j\tilde\nu_j^{3}/N$; this is the factor by which the card's formula converts the band
integral into the summed line rates. -/
theorem avgInvCube_constMomentShape_inv {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) :
    (avgInvCube nu (constMomentShape nu))⁻¹ = (∑ j, (nu j) ^ 3) / (N : ℝ) := by
  rw [avgInvCube_constMomentShape hN nu hnu, inv_div]

/-! ## Positivity of the spectral average -/

/-- The spectral average of a band with positive weights and positive wavenumbers is positive. -/
theorem avgInvCube_pos {N : ℕ} (hN : 0 < N) {nu F : Fin N → ℝ}
    (hnu : ∀ i, 0 < nu i) (hF : ∀ i, 0 < F i) : 0 < avgInvCube nu F := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold avgInvCube
  refine div_pos ?_ ?_
  · exact Finset.sum_pos (fun i _ => by have := hnu i; have := hF i; positivity)
      Finset.univ_nonempty
  · exact Finset.sum_pos (fun i _ => hF i) Finset.univ_nonempty

/-- The denominator $\int F$ of the spectral average is positive for admissible shapes. -/
theorem shapeSum_pos {N : ℕ} (hN : 0 < N) {F : Fin N → ℝ} (hF : ∀ i, 0 < F i) :
    0 < shapeSum F := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold shapeSum
  exact Finset.sum_pos (fun i _ => hF i) Finset.univ_nonempty

/-! ## Invariance under rescaling of the shape -/

/-- Only the *shape* matters: rescaling all spectral weights by a nonzero constant leaves the
card's inverse-cube average unchanged.  In particular the normalization of $F$ is irrelevant,
as the card's ratio form already indicates. -/
theorem avgInvCube_smul {N : ℕ} (nu F : Fin N → ℝ) (c : ℝ) (hc : c ≠ 0) :
    avgInvCube nu (fun i => c * F i) = avgInvCube nu F := by
  unfold avgInvCube
  have hnum : (∑ i, c * F i / (nu i) ^ 3) = c * ∑ i, F i / (nu i) ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hden : (∑ i, c * F i) = c * ∑ i, F i := by rw [Finset.mul_sum]
  rw [hnum, hden]
  by_cases hB : (∑ i, F i) = 0
  · rw [hB, mul_zero, div_zero, div_zero]
  · field_simp [hB, hc]

/-- The inverse-cube spectral average is covariant under a rescaling of all wavenumbers:
$\langle(s\tilde\nu)^{-3}\rangle_{Av}=s^{-3}\langle\tilde\nu^{-3}\rangle_{Av}$.  This is the
identity behind the card's "wavenumber in $\mathrm{cm^{-1}}$" convention: expressing the same
band in $\mathrm{m^{-1}}$ multiplies the average by $10^{-6}$. -/
theorem avgInvCube_scale {N : ℕ} (nu F : Fin N → ℝ) (s : ℝ) (hnu : ∀ i, 0 < nu i) :
    avgInvCube (fun i => s * nu i) F = (s ^ 3)⁻¹ * avgInvCube nu F := by
  unfold avgInvCube
  have hterm : ∀ i : Fin N, F i / (s * nu i) ^ 3 = (s ^ 3)⁻¹ * (F i / (nu i) ^ 3) := by
    intro i
    have hi : nu i ≠ 0 := ne_of_gt (hnu i)
    field_simp
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  ring

/-- The demo band has positive wavenumbers. -/
theorem demoNu_pos : ∀ i, 0 < demoNu i := by
  intro i
  fin_cases i <;> norm_num [demoNu]

end SB
