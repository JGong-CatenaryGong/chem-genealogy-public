import Statements

set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-!
# HEN — proofs

All results are stated for the algebraic skeleton of the hydrogenic
solution: reduced mass, Bohr-radius scaling, Rydberg energy, the level
formula, radial-node counting and the `n²` degeneracy. The Schrödinger
equation, the associated Laguerre polynomials and normalization integrals
are outside this artifact (see `premise_gaps`).
-/

namespace HEN

/-! ## Reduced mass -/

theorem reducedMass_pos {me M : ℝ} (hme : 0 < me) (hM : 0 < M) :
    0 < reducedMass me M := by
  unfold reducedMass
  exact div_pos (mul_pos hme hM) (by linarith)

theorem reducedMass_lt {me M : ℝ} (hme : 0 < me) (hM : 0 < M) :
    reducedMass me M < me := by
  unfold reducedMass
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < me + M)]
  nlinarith

theorem reducedMass_pos_statement (me M : ℝ) : reducedMassStatement me M :=
  fun hme hM => reducedMass_pos hme hM

theorem reducedMass_bound_statement (me M : ℝ) : reducedMassBoundStatement me M :=
  fun hme hM => reducedMass_lt hme hM

/-! ## Bohr radius -/

theorem bohrRadius_scaling {mu me e eps0 hbar : ℝ} (hmu : mu ≠ 0) (hme : me ≠ 0) :
    bohrRadius mu e eps0 hbar = bohrRadius me e eps0 hbar * (me / mu) := by
  unfold bohrRadius
  field_simp

theorem bohrRadius_statement (mu me e eps0 hbar : ℝ) :
    bohrRadiusStatement mu me e eps0 hbar :=
  fun hmu hme => bohrRadius_scaling (e := e) (eps0 := eps0) (hbar := hbar) hmu hme

/-! ## Rydberg energy -/

theorem rydberg_pos {me e eps0 hbar : ℝ} (hme : 0 < me) (he : e ≠ 0) (heps : 0 < eps0)
    (hh : hbar ≠ 0) : 0 < rydbergEnergy me e eps0 hbar := by
  unfold rydbergEnergy
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have he4 : 0 < e ^ 4 := by
    have := mul_pos he2 he2
    calc (0 : ℝ) < e ^ 2 * e ^ 2 := this
      _ = e ^ 4 := by ring
  have hpi : 0 < 4 * Real.pi * eps0 := by positivity
  have hden : 0 < 2 * (4 * Real.pi * eps0) ^ 2 * hbar ^ 2 := by
    have h1 : 0 < (4 * Real.pi * eps0) ^ 2 := pow_two_pos_of_ne_zero (ne_of_gt hpi)
    have h2 : 0 < hbar ^ 2 := pow_two_pos_of_ne_zero hh
    positivity
  exact div_pos (mul_pos hme he4) hden

theorem rydberg_statement (me e eps0 hbar : ℝ) : rydbergStatement me e eps0 hbar :=
  fun hme he heps hh => rydberg_pos hme he heps hh

/-! ## Level formula -/

theorem levelEnergy_neg {mu me Z ER : ℝ} (hmu : 0 < mu) (hme : 0 < me) (hZ : Z ≠ 0)
    (hER : 0 < ER) {n : ℕ} (hn : 0 < n) : levelEnergy mu me Z ER n < 0 := by
  unfold levelEnergy
  have hcoef : 0 < (mu / me) * Z ^ 2 * ER := by
    have hZ2 : 0 < Z ^ 2 := pow_two_pos_of_ne_zero hZ
    exact mul_pos (mul_pos (div_pos hmu hme) hZ2) hER
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) ^ 2 := pow_pos hnR 2
  rw [show -(mu / me) * Z ^ 2 * ER / (n : ℝ) ^ 2 =
      (-((mu / me) * Z ^ 2 * ER)) / (n : ℝ) ^ 2 by ring]
  exact div_neg_of_neg_of_pos (by linarith) hden

theorem energy_neg_statement (mu me Z ER : ℝ) : energyNegStatement mu me Z ER :=
  fun hmu hme hZ hER n hn => levelEnergy_neg hmu hme hZ hER hn

theorem energy_indep_statement (mu me Z ER : ℝ) (n : ℕ) : energyIndepStatement mu me Z ER n :=
  fun _ _ _ => rfl

theorem levelEnergy_ratio {mu me Z ER : ℝ} {n : ℕ} (hn : 0 < n) (hmu : mu ≠ 0)
    (hme : me ≠ 0) (hZ : Z ≠ 0) (hER : ER ≠ 0) :
    levelEnergy mu me Z ER n / levelEnergy mu me Z ER (n + 1) =
      ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
  have hc : (mu / me) * Z ^ 2 * ER ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hmu hme) (pow_ne_zero 2 hZ)) hER
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [levelEnergy, Nat.cast_add, Nat.cast_one]
  field_simp

theorem ladder_statement (mu me Z ER : ℝ) : ladderStatement mu me Z ER :=
  fun n hn hmu hme hZ hER => levelEnergy_ratio hn hmu hme hZ hER

theorem ground_statement (mu me Z ER : ℝ) : groundStatement mu me Z ER := by
  unfold groundStatement levelEnergy
  norm_num

/-! ## Radial nodes -/

theorem nodes_statement (n l : ℕ) : nodesStatement n l := by
  intro h
  unfold radialNodes
  omega

theorem nodes_zero_statement (n l : ℕ) : nodesZeroStatement n l := by
  intro h
  unfold radialNodes
  omega

theorem nodes_ground : radialNodes 1 0 = 0 := rfl

/-! ## Degeneracy -/

theorem degeneracy_eq (n : ℕ) : degeneracy n = n ^ 2 := by
  induction n with
  | zero => simp [degeneracy]
  | succ k ih =>
    show (Finset.range (k + 1)).sum (fun l => 2 * l + 1) = (k + 1) ^ 2
    rw [Finset.sum_range_succ, ← degeneracy, ih]
    ring

theorem spin_degeneracy_eq (n : ℕ) : degeneracyWithSpin n = 2 * n ^ 2 := by
  unfold degeneracyWithSpin
  rw [degeneracy_eq]

/-! ## Dimensions -/

theorem rho_dimension_statement : rhoDimensionStatement := by
  unfold rhoDimensionStatement
  decide

theorem density_dimension_statement : densityDimensionStatement := by
  unfold densityDimensionStatement
  decide

/-! ## Composite result -/

theorem Result_proof (me M mu Z ER e eps0 hbar : ℝ) (n : ℕ)
    (hme : 0 < me) (hM : 0 < M) (hmu : 0 < mu) (he : 0 < e) (heps : 0 < eps0)
    (hh : 0 < hbar) (hZ : Z ≠ 0) (hER : 0 < ER) (hn : 0 < n) :
    Result me M mu Z ER e eps0 hbar n := by
  intro _ _ _ _ _ _ _ _ _
  refine ⟨reducedMass_pos_statement me M, reducedMass_bound_statement me M,
    bohrRadius_statement mu me e eps0 hbar,
    rydberg_statement me e eps0 hbar,
    energy_neg_statement mu me Z ER,
    ladder_statement mu me Z ER, ?_, ?_⟩
  · exact degeneracy_eq n
  · exact spin_degeneracy_eq n

/-! ## Concrete witness: hydrogen-like numbers for `m_e = M = 1`, `Z = 1` -/

theorem witness :
    reducedMass 1 1 = 1 / 2 ∧
    levelEnergy (reducedMass 1 1) 1 1 1 1 = -(1 / 2) ∧
    levelEnergy (reducedMass 1 1) 1 1 1 2 = -(1 / 8) ∧
    degeneracy 1 = 1 ∧ degeneracy 2 = 4 ∧ degeneracy 3 = 9 ∧
    degeneracyWithSpin 2 = 8 ∧ radialNodes 4 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold reducedMass; norm_num
  · unfold levelEnergy reducedMass; norm_num
  · unfold levelEnergy reducedMass; norm_num
  · decide
  · decide
  · decide
  · decide
  · rfl

end HEN
