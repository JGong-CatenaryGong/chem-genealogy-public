/-
  Theory TH-000055 — Hückel Molecular-Orbital Theory (HMO)
  Statements module: the reported secular determinant, the three-carbon-chain
  π energies, the total π energy and delocalization energy, plus the required
  non-triviality checks.

  Reported statement (statement_en, verbatim scope):
  * $H_{ii} = \alpha$, $H_{ij} = \beta$ for bonded atom pairs and $0$
    otherwise, $S_{ij} = \delta_{ij}$;
  * the π energies follow from $\det(H_{ij} - E\delta_{ij}) = 0$;
  * for a three-carbon chain the determinant with entries $\alpha - E$ and
    $\beta$ gives $E = \alpha + \sqrt{2}\beta,\ \alpha,\ \alpha - \sqrt{2}\beta$;
  * the total π energy is the sum over occupied orbitals;
  * the delocalization energy is measured relative to localized ethylene-like
    π bonds.

  Formalization discipline applied:
  * The secular equation and the three-carbon-chain spectrum are stated with
    quantifiers over all $\alpha, \beta, E \in \mathbb{R}$ and no added
    hypotheses; in particular the spectrum theorem is unconditional.
  * The card does not state the sign convention for the resonance integral
    $\beta$ nor an explicit orbital-filling rule. The identification of which
    orbitals are occupied is therefore handled with explicit hypotheses in
    the dedicated ordering/filling results, not smuggled into the main
    spectrum theorem (see report.json, premise_gap).
-/
import Mathlib
import Definitions

namespace Huckel
namespace HMO

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ### From the LCAO secular equations to the secular determinant -/

/-- **Secular determinant versus LCAO secular equations.** Under zero overlap,
the secular determinant vanishes at $E$ exactly when the LCAO secular
equations $(H - E\,\mathbf{1})c = 0$ possess a nonzero coefficient vector,
i.e. when $Hc = Ec$ has a nontrivial solution. This is the step from the
secular equations quoted in the card to the determinant condition
$\det(H_{ij} - E\delta_{ij}) = 0$. -/
theorem secDet_eq_zero_iff_exists_nontrivial_solution
    (H : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) :
    secDet H E = 0 ↔ HasNontrivialSolution H E := by
  rw [secDet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨c, hc, hmul⟩
    refine ⟨c, hc, ?_⟩
    rw [secularEquation]
    rw [Matrix.sub_mulVec] at hmul
    rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hmul
    exact sub_eq_zero.mp hmul
  · rintro ⟨c, hc, hmul⟩
    refine ⟨c, hc, ?_⟩
    rw [secularEquation] at hmul
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
    exact sub_eq_zero.mpr hmul

/-! ### Secular determinant of the three-carbon chain -/

/-- **Secular determinant of the three-carbon chain.** With the Hückel
approximations the determinant has entries $\alpha - E$ on the diagonal and
$\beta$ on the two bonds, and evaluates to
$(\alpha - E)^3 - 2\beta^2(\alpha - E)$. -/
theorem chain3_secDet_eq (α β E : ℝ) :
    secDet (chain3Hamiltonian α β) E = (α - E) ^ 3 - 2 * β ^ 2 * (α - E) := by
  rw [secDet, Matrix.det_fin_three]
  simp [chain3Hamiltonian, hamiltonian, chain3Bonded, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply]
  ring

/-- **Three-carbon-chain π energies (main reported statement).**
$E$ is a π orbital energy of the three-carbon chain, i.e. it solves
$\det(H_{ij} - E\delta_{ij}) = 0$, exactly when
$E = \alpha + \sqrt{2}\beta$, $E = \alpha$, or $E = \alpha - \sqrt{2}\beta$.
No hypothesis is added beyond the Theory Card; the statement holds for all
real $\alpha$ and $\beta$. -/
theorem chain3_pi_energies (α β E : ℝ) :
    IsPiEnergy (chain3Hamiltonian α β) E ↔
      E = α + Real.sqrt 2 * β ∨ E = α ∨ E = α - Real.sqrt 2 * β := by
  rw [IsPiEnergy, chain3_secDet_eq]
  have hfac : (α - E) ^ 3 - 2 * β ^ 2 * (α - E)
      = (α - E) * (α - E - Real.sqrt 2 * β) * (α - E + Real.sqrt 2 * β) := by
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h : (α - E) * (α - E - Real.sqrt 2 * β) * (α - E + Real.sqrt 2 * β)
        = (α - E) * ((α - E) ^ 2 - (Real.sqrt 2 * β) ^ 2) := by ring
    rw [h, mul_pow, hs]
    ring
  constructor
  · intro h
    rw [hfac] at h
    rcases mul_eq_zero.mp h with h0 | h3
    · rcases mul_eq_zero.mp h0 with h1 | h2
      · right; left; linarith
      · right; right; linarith
    · left; linarith
  · rintro (rfl | rfl | rfl) <;> rw [hfac] <;> ring

/-! ### Occupation and total π energy of the three-carbon chain -/

/-- Under the standard convention $\beta < 0$, the reported orbital energies
are ordered as $\alpha + \sqrt{2}\beta < \alpha < \alpha - \sqrt{2}\beta$.
This justifies the filling used for the total π energy; it is an auxiliary
ordering check and is not needed for the spectrum theorem. -/
theorem chain3_orbital_ordering (α β : ℝ) (hβ : β < 0) :
    chain3OrbitalEnergies α β 0 < chain3OrbitalEnergies α β 1 ∧
      chain3OrbitalEnergies α β 1 < chain3OrbitalEnergies α β 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · simp [chain3OrbitalEnergies]
    nlinarith
  · simp [chain3OrbitalEnergies]
    nlinarith

/-- **Total π energy of the three-carbon chain.** The chain carries three π
electrons, and the occupation vector `chain3Occupation` places two electrons
in the orbital listed first in `chain3OrbitalEnergies` and one in the second.
The total π energy, i.e. the sum over occupied orbitals, is then
$2(\alpha + \sqrt{2}\beta) + \alpha = 3\alpha + 2\sqrt{2}\beta$.
Under the standard convention $\beta < 0$, `chain3_orbital_ordering` shows
that the first two listed orbitals are indeed the two lowest ones. -/
theorem chain3_total_pi_energy (α β : ℝ) :
    totalPiEnergy (chain3OrbitalEnergies α β) chain3Occupation
      = 3 * α + 2 * Real.sqrt 2 * β := by
  simp [totalPiEnergy, chain3OrbitalEnergies, chain3Occupation, Fin.sum_univ_succ]
  ring

/-- The localized ethylene-like reference energy of the three-carbon chain:
one ethylene π bond (two electrons in the bonding orbital of energy
$\alpha + \beta$ under the standard convention $\beta < 0$) plus the unpaired
p electron at $\alpha$, i.e. $3\alpha + 2\beta$. -/
theorem chain3_localized_energy (α β : ℝ) :
    chain3LocalizedEnergy α β = 3 * α + 2 * β := by
  simp [chain3LocalizedEnergy]
  ring

/-- **Delocalization energy of the three-carbon chain.**
Measured relative to the localized ethylene-like reference, the total π energy
gives $E_\pi - E_{\text{loc}} = 2(\sqrt{2} - 1)\beta$. -/
theorem chain3_delocalization_energy (α β : ℝ) :
    delocalizationEnergy
        (totalPiEnergy (chain3OrbitalEnergies α β) chain3Occupation)
        (chain3LocalizedEnergy α β)
      = 2 * (Real.sqrt 2 - 1) * β := by
  rw [delocalizationEnergy, chain3_total_pi_energy, chain3_localized_energy]
  ring

/-! ### Non-triviality checks (formalization discipline, item 6) -/

/-- **Non-degeneracy of the three-carbon-chain spectrum.** For $\beta \neq 0$
the three reported π energies are pairwise distinct, so the spectrum theorem
non-vacuously identifies three different orbital energies. -/
theorem chain3_spectrum_nontrivial (α β : ℝ) (hβ : β ≠ 0) :
    α + Real.sqrt 2 * β ≠ α ∧ α ≠ α - Real.sqrt 2 * β ∧
      α + Real.sqrt 2 * β ≠ α - Real.sqrt 2 * β := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hβ
    nlinarith
  · intro h
    apply hβ
    nlinarith
  · intro h
    apply hβ
    nlinarith

/-- **The secular equation is a genuine constraint.** There exist real numbers
that are not π energies of the three-carbon chain: for $\alpha = 0$,
$\beta = 1$ the value $E = 1$ gives secular determinant $1 \neq 0$. -/
theorem chain3_secular_not_trivial :
    ∃ E : ℝ, ¬ IsPiEnergy (chain3Hamiltonian 0 1) E := by
  refine ⟨1, ?_⟩
  rw [IsPiEnergy, chain3_secDet_eq]
  norm_num

/-- **The model class is inhabited with a non-degenerate, physically oriented
parameter choice.** There exist $\alpha, \beta, E$ with $\beta < 0$ such that
$E$ is a π energy of the three-carbon chain; witness
$\alpha = 0$, $\beta = -1$, $E = -\sqrt{2}$. -/
theorem nontrivial_model_inhabited :
    ∃ α β E : ℝ, β < 0 ∧ IsPiEnergy (chain3Hamiltonian α β) E := by
  refine ⟨0, -1, -Real.sqrt 2, by norm_num, ?_⟩
  rw [chain3_pi_energies]
  left
  ring

/-- **Non-vanishing delocalization energy.** For $\beta \neq 0$ the computed
delocalization energy $2(\sqrt{2} - 1)\beta$ is nonzero, so the comparison
with the localized reference is non-trivial. -/
theorem chain3_delocalization_energy_ne_zero (α β : ℝ) (hβ : β ≠ 0) :
    delocalizationEnergy
        (totalPiEnergy (chain3OrbitalEnergies α β) chain3Occupation)
        (chain3LocalizedEnergy α β) ≠ 0 := by
  rw [chain3_delocalization_energy]
  have h2 : Real.sqrt 2 - 1 ≠ 0 := by
    intro h
    have hs : Real.sqrt 2 = 1 := by linarith
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact mul_ne_zero (mul_ne_zero two_ne_zero h2) hβ

end

end HMO
end Huckel
