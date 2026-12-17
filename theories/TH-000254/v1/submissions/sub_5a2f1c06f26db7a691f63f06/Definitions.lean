import ChemLean.Kernel.Units

/-!
# Morphology-resolved emission-yield response: definitions (TH-000254)

This file fixes the agent-specified objects of the theory card
"Polymorph and Amorphous Morphology Mechanism Selection" (AIE-MORPH).

For each morphology `m` and environment `s ∈ {ref, agg}` the card prescribes
radiative rates `k_{r,m,s} > 0` and total nonradiative rates
`k_{nr,m,s} ≥ 0`, both expressed in one common inverse-time unit.  The
emission yield is the branching ratio `Φ = k_r / (k_r + k_nr)` and the
morphology-resolved aggregation response is `Δ = Φ_agg - Φ_ref`.  The signed
discriminant `D = k_{r,agg} k_{nr,ref} - k_{r,ref} k_{nr,agg}` is the object
whose sign is compared in the exact criterion.

The environment type `Env` has exactly the two constructors `ref` and `agg`.
The rate family is indexed by an arbitrary morphology type `M`; no structure,
topology, or ordering on `M` is needed.  The unit convention is documented by
`rateConvention`, which reuses the shared kernel record
`ChemLean.Kernel.QuantityConvention`.
-/

namespace AIEMORPH

open ChemLean.Kernel

/-- The two environments compared in the theory card: a reference environment
`ref` and an aggregated environment `agg`. -/
inductive Env where
  | ref
  | agg
  deriving DecidableEq, Repr

/-- Emission quantum yield `Φ = k_r / (k_r + k_nr)` for a pair of radiative
and total nonradiative rates given in the same inverse-time unit. -/
noncomputable def phi (kr knr : ℝ) : ℝ :=
  kr / (kr + knr)

/-- Morphology-resolved aggregation response `Δ = Φ_agg - Φ_ref` for a single
morphology described by its four rates. -/
noncomputable def delta (krAgg knrAgg krRef knrRef : ℝ) : ℝ :=
  phi krAgg knrAgg - phi krRef knrRef

/-- Signed discriminant `D = k_{r,agg} k_{nr,ref} - k_{r,ref} k_{nr,agg}`.
Its sign is the exact sign of the response whenever the two denominators are
positive. -/
def discriminant (krAgg knrAgg krRef knrRef : ℝ) : ℝ :=
  krAgg * knrRef - krRef * knrAgg

/-- Morphology-resolved response of a rate family indexed by morphologies
`M` and environments `Env`, evaluated at morphology `m`. -/
noncomputable def responseAt {M : Type*} (kr knr : M → Env → ℝ) (m : M) : ℝ :=
  delta (kr m Env.agg) (knr m Env.agg) (kr m Env.ref) (knr m Env.ref)

/-- Signed discriminant of a rate family, evaluated at morphology `m`. -/
def discriminantAt {M : Type*} (kr knr : M → Env → ℝ) (m : M) : ℝ :=
  discriminant (kr m Env.agg) (knr m Env.agg) (kr m Env.ref) (knr m Env.ref)

/-- Units and reference convention of the rate-competition criterion, reusing
the shared kernel `ChemLean.Kernel.QuantityConvention`.  All rates share one
inverse-time unit; the yield and the response are dimensionless, while the
discriminant carries squared rate units.  No thermodynamic standard state is
used. -/
def rateConvention : QuantityConvention where
  symbol := "k_{r,m,s}, k_{nr,m,s}, Φ_{m,s}, Δ_m, D_m"
  unit := "rates in one common inverse-time unit (e.g. s⁻¹); Φ and Δ dimensionless; D has squared rate units"
  reference := "agent-specified morphology-resolved rate-competition criterion; no thermodynamic standard state"

end AIEMORPH
