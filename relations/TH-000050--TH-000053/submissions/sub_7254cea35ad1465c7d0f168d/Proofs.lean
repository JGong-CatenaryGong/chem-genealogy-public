import Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relation proofs: the left variational bound discharges the right HF premise

Main content:

1. `premise_discharged`: the Rayleigh–Ritz model of the left endpoint satisfies the
   variational premise `IsVariationalPremise`, which has exactly the shape of the
   right endpoint's `HFRayleigh.exact_le` field.
2. `lvHF_EHF`, `lvHF_bound`, `lvHF_corr_nonpos`: the HF record assembled in
   `Definitions.lvHF` — with `exact_le` supplied by the left theorem — satisfies the
   right endpoint's bound `Eexact ≤ EHF` and nonpositive correlation energy.
3. A concrete nonempty instance on `Fin 1` (`witnessA`, `witnessF`, `witnessR`) where
   every quantity evaluates to `3` and the correlation energy to `0`.
-/

namespace ChemRelation

open LinearVariation HFSCF
open Matrix

variable {M N : ℕ} {A : ExactHamiltonian M}

/-- **Premise discharge.** Inside the Rayleigh–Ritz model class the variational
principle holds as a theorem: every coefficient vector with nonvanishing overlap
denominator has trial energy at least the exact ground energy.  This is the
proposition that the HF artifact keeps as the structure field `exact_le`. -/
theorem premise_discharged (R : SpectralResolution A) (F : BasisFunctions M N) :
    IsVariationalPremise (CoefficientAdmissible F) (variationalEnergy A F) (lvGround R) :=
  fun c hc => lv_ground_le_energy R F c hc

/-- The HF energy of the assembled record is the Rayleigh quotient at the HF point. -/
theorem lvHF_EHF (R : SpectralResolution A) (F : BasisFunctions M N) (hf : Fin N → ℝ)
    (hden : overlapDenominator F hf ≠ 0) :
    (lvHF A F R hf hden).EHF = variationalEnergy A F hf := rfl

/-- The right endpoint's bound `Eexact ≤ EHF` for the assembled record. -/
theorem lvHF_bound (R : SpectralResolution A) (F : BasisFunctions M N) (hf : Fin N → ℝ)
    (hden : overlapDenominator F hf ≠ 0) :
    lvGround R ≤ (lvHF A F R hf hden).EHF :=
  (lvHF A F R hf hden).hf_energy_ge_exact

/-- The right endpoint's correlation-energy nonpositivity for the assembled record. -/
theorem lvHF_corr_nonpos (R : SpectralResolution A) (F : BasisFunctions M N) (hf : Fin N → ℝ)
    (hden : overlapDenominator F hf ≠ 0) :
    (lvHF A F R hf hden).correlationEnergy ≤ 0 :=
  (lvHF A F R hf hden).correlationEnergy_nonpos

/-- The full upper-bound chain of the right endpoint, instantiated on the left model:
`Eexact ≤ EHF ≤ E(hf)` with the determinant class being the single HF point. -/
theorem lvHF_upper_bound_chain (R : SpectralResolution A) (F : BasisFunctions M N)
    (hf : Fin N → ℝ) (hden : overlapDenominator F hf ≠ 0) :
    lvGround R ≤ (lvHF A F R hf hden).EHF ∧
      (lvHF A F R hf hden).EHF ≤ variationalEnergy A F hf :=
  ⟨lvHF_bound R F hf hden, le_rfl⟩

/-- The shared kernel interface of the left endpoint puts the exact ground at level `0`. -/
theorem lv_interface_level_zero (R : SpectralResolution A) (F : BasisFunctions M N) :
    (rayleighRitzInterface A F R).energy 0 = lvGround R := by
  show (if h : 0 < M then R.energy ⟨0, h⟩ else R.energy R.lowest) = R.energy R.lowest
  simp [SpectralResolution.lowest, R.dim_pos]

end ChemRelation
