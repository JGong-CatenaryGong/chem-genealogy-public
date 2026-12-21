import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — ESIPT two-state network (TH-000242) vs heterogeneous decay (TH-000255)

The ESIPT normal-state survival `N(t)/N0 = exp(-(k_N+k_PT)t)` is a
single-environment heterogeneous-decay trace (weight one, rate `Γ = k_N+k_PT`).
The ESIPT tautomer radiative trace, normalized by its total photon count, starts
at zero at `t=0`, whereas every heterogeneous-decay trace is normalized to one
at `t=0`; it therefore cannot be represented by any positive-weight
exponential mixture.
-/

noncomputable section

namespace ChemRelation

open ESIPT AIEHET

/-- Homogeneous single-environment decay model with rate equal to the ESIPT
normal-state total loss rate `Γ = k_N + k_PT`. -/
noncomputable def normalModel (p : ESIPT.Params) : AIEHET.DecayModel Unit where
  w := fun _ => 1
  w_pos := by intro i; norm_num
  w_sum := by simp
  rate := fun _ => ESIPT.Γ p
  rate_nonneg := fun _ => le_of_lt (ESIPT.Γ_pos p)

/-- Time-resolved tautomer radiative emission normalized by the total tautomer
photon count. -/
noncomputable def normalizedTautomerEmission (p : ESIPT.Params) (N0 k_r : ℝ) (t : ℝ) : ℝ :=
  k_r * ESIPT.tautomerPop p N0 t / ESIPT.photonCount p N0 k_r

end ChemRelation
