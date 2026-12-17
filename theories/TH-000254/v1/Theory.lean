import Definitions
import Statements
import Proofs

/-!
# Polymorph and Amorphous Morphology Mechanism Selection (TH-000254, AIE-MORPH)

This artifact formalizes the theory card's exact sign criterion for the change
of the emission yield between a reference environment `ref` and an aggregated
environment `agg`.

For each morphology `m` and environment `s ∈ {ref, agg}`, the card prescribes
`k_{r,m,s} > 0` and `k_{nr,m,s} ≥ 0` in one common inverse-time unit, and
defines `Φ_{m,s} = k_{r,m,s}/(k_{r,m,s} + k_{nr,m,s})` and
`Δ_m = Φ_{m,agg} - Φ_{m,ref}`.  The main theorem
`AIEMORPH.response_sign_criterion` proves the three equivalences

* `Δ_m > 0  ↔ k_{r,m,agg} k_{nr,m,ref} > k_{r,m,ref} k_{nr,m,agg}`,
* `Δ_m = 0  ↔ k_{r,m,agg} k_{nr,m,ref} = k_{r,m,ref} k_{nr,m,agg}`,
* `Δ_m < 0  ↔ k_{r,m,agg} k_{nr,m,ref} < k_{r,m,ref} k_{nr,m,agg}`.

The algebraic identity `AIEMORPH.responseAt_eq_discriminantAt_div` clears the
two positive denominators and exhibits the signed discriminant
`D_m = k_{r,m,agg} k_{nr,m,ref} - k_{r,m,ref} k_{nr,m,agg}` as the sole
sign-carrying factor.  The corollary `AIEMORPH.channel_sign_switch` records
that changing only the radiative channel or only the nonradiative channel can
switch the sign of the aggregation response.  The witness family in
`Proofs/Witness.lean` realizes `Δ = 1/6` and `Δ = -1/6` from the same
reference rates, so both strict branches are nonvacuous.

No universal ordering of crystalline, amorphous, defect-rich, or
surface-dominated forms is asserted.  The rates are primitive inputs; changes
in absorption, excited-state populations, measurement gains, species identity,
and individual nonradiative pathways are outside the model.  The units
convention reuses the shared kernel record `ChemLean.Kernel.QuantityConvention`
through `AIEMORPH.rateConvention`.
-/
