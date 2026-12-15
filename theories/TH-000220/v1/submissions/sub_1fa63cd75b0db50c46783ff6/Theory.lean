import Definitions
import Statements
import Proofs

/-!
# Vibrational Second-Order Perturbation Theory and Resonant Denominators (TH-000220)

This artifact formalizes the compact second-order vibrational energy expression

`G(v) = G0 + Σ_r ω_r (v_r + 1/2) + Σ_{s ≥ r} χ_rs (v_r + 1/2)(v_s + 1/2)`

of the VPT2 Theory Card, its zero-point specialization, the published
anharmonicity constants of Eqs. (23)–(24), and the nonvanishing condition on
the resonance denominators.

Main declarations:

* `VPT2.chiDiag`, `VPT2.chiOff`, `VPT2.chi`: the published diagonal and
  off-diagonal VPT2 anharmonicity constants, and their assembly into `χ`.
* `VPT2.chi_symm`: the off-diagonal constants are symmetric under exchange of
  mode indices, using the stated force-constant and Coriolis symmetries.
* `VPT2.zeroPointEnergy_eq_formula`: the exact zero-point energy
  `G(0) = G0 + Σ_r ω_r/2 + Σ_{s ≥ r} χ_rs/4`.
* `VPT2.not_regular_of_fermi`, `VPT2.not_regular_of_combination` and their
  variants: vanishing Fermi or combination denominators make the model
  non-regular, i.e. ordinary second-order VPT2 is not applicable.
* `VPT2.oneModeModel_regular` and the negative/positive anharmonic-zero-point
  witnesses: the regularity predicate is nonvacuous and the anharmonic
  zero-point correction is not forced to have one sign.
* `VPT2.resonantModel_not_regular`: a two-mode Fermi-resonant model is
  explicitly non-regular.

The artifact does not claim that the anharmonic zero-point correction is
always positive, and it does not develop the deperturbed or variational
resonance treatments recommended near a resonance.  It also does not assert
that the denominators are nonzero for arbitrary models; `VPT2.Regular` is an
explicit hypothesis for the applicability of the ordinary formulas.
-/
