import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — bridge premise and concrete constructions

Relation explored: **TH-000224 (SGM, excited-state SCF stationarity and
squared-gradient minimization)** vs **TH-000227 (ACHYB, adiabatic-connection
correlation-energy integral)**.

The two accepted artifacts speak about disjoint mathematical objects:

* SGM: a smooth electronic energy `E` on the finite-dimensional orbital
  rotation space `Fin K → ℝ`, its orbital gradient `G`, Hessian quadratic
  form `H`, and the squared-gradient objective `J(κ) = ∑ᵢ G(κ)ᵢ²`.
* ACHYB: a density-fixed adiabatic-connection path `λ ↦ Ψ_λ` of ground states,
  the integrand `W_λ = ⟨Ψ_λ|V_ee|Ψ_λ⟩ − U[ρ]`, and the exact correlation
  energy `E_c = ∫₀¹ [⟨Ψ_λ|V_ee|Ψ_λ⟩ − ⟨Ψ_0|V_ee|Ψ_0⟩] dλ`.

The single point where the two theories genuinely meet is the **fully
interacting endpoint** `λ = 1` of the adiabatic connection: its ground state
`Ψ₁` is, by the orbital-variational reading of the theory card ("`Ψ₁` is the
fully interacting ground state"), the minimizer of the interacting energy
functional.  SGM's card, in turn, treats every SCF stationary point —
Aufbau or not — as a zero of the squared gradient.  The bridge premise below
makes this meeting point explicit: it postulates an identification (a
bijection of the carrier sets) between the orbital-rotation coordinates and
the path states under which the SGM energy `E` *is* the fully interacting
energy functional `energyAt P 1`.  Under this explicit hypothesis the
λ = 1 ground state pulls back to a global minimum of `E`, hence to an SCF
stationary point with vanishing squared gradient, while the correlation
energy keeps its exact integral form: a conditional composition of the two
accepted results.  Without the bridge the two interfaces share no object and
no relation is established (recorded in `report.json`, not claimed as
"unrelated").
-/

namespace ChemRelation

open MeasureTheory Set
open scoped Interval BigOperators

/-- **BP1 (explicit bridge premise).**
An orbital-rotation model `M : SGM.RotationModel K` and a density-fixed
adiabatic-connection path `P : ChemLean.ACHYB.AdiabaticConnectionPath` are
bridged when there is a bijection `f` between the orbital-rotation space
`SGM.Rot K` and the path state type `P.State` such that the SGM energy
functional agrees with the fully interacting (`λ = 1`) path energy pulled
back along `f`:

`M.E κ = ChemLean.ACHYB.energyAt P 1 (f κ)` for every `κ`.

Physical reading: `Ψ₁ = P.groundState 1` is the fully interacting ground
state of the path; viewed in orbital-rotation coordinates it is the
minimizer of the same electronic energy whose orbital gradient defines SCF
stationarity.  The admissibility clause says the orbital-rotation
coordinates range only over admissible states, so the path's
`groundState_minimizes` at `λ = 1` can be pulled back to *every* orbital
point.  This is the hypothesis class of the composed result; it is kept as
an explicit hypothesis of `ChemRelation.Result` and its inhabitance is
exhibited by `ChemRelation.shiftModel`/`ChemRelation.shiftPath` in
`ChemRelation.witness_instance`. -/
def bridgePremise {K : ℕ} (M : SGM.RotationModel K)
    (P : ChemLean.ACHYB.AdiabaticConnectionPath) : Prop :=
  ∃ f : SGM.Rot K → P.State, Function.Bijective f ∧
    (∀ κ : SGM.Rot K, P.admissible (f κ)) ∧
    ∀ κ : SGM.Rot K, M.E κ = ChemLean.ACHYB.energyAt P 1 (f κ)

/-- Concrete bridged orbital model: the shifted quadratic
`E(κ) = (κ₀ − 1)²/2 + 3/2` on `SGM.Rot 1`, with gradient `G(κ)ᵢ = κ₀ − 1`
and Hessian form `H κ v = (v₀)²`.  Its unique global minimum sits at
`κ₀ = 1`, so it is not a degenerate constant model: the pulled-back ground
state below is singled out by the energy landscape. -/
noncomputable def shiftModel : SGM.RotationModel 1 where
  E := fun κ => (κ 0 - 1) ^ 2 / 2 + 3 / 2
  G := fun κ => fun _ => κ 0 - 1
  H := fun _ v => (v 0) ^ 2
  hasLineDeriv := by
    intro κ v t
    rw [Fin.sum_univ_one]
    show HasDerivAt (fun s : ℝ => ((κ + s • v) 0 - 1) ^ 2 / 2 + 3 / 2)
        (((κ + t • v) 0 - 1) * v 0) t
    have h1 : HasDerivAt (fun s : ℝ => s * v 0) (v 0) t := by
      simpa using (hasDerivAt_id t).mul_const (v 0)
    have hlin : HasDerivAt (fun s : ℝ => (κ 0 - 1) + s * v 0) (v 0) t := by
      simpa using h1.const_add (κ 0 - 1)
    have hfun1 : (fun s : ℝ => (κ + s • v) 0 - 1) = fun s : ℝ => (κ 0 - 1) + s * v 0 := by
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hfun1] at hlin
    have hpow : HasDerivAt (fun s : ℝ => ((κ + s • v) 0 - 1) ^ 2)
        (2 * ((κ + t • v) 0 - 1) ^ (2 - 1) * v 0) t := hlin.pow 2
    have hmul : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * ((κ + s • v) 0 - 1) ^ 2)
        ((1 / 2 : ℝ) * (2 * ((κ + t • v) 0 - 1) ^ (2 - 1) * v 0)) t :=
      hpow.const_mul (1 / 2)
    have hadd : HasDerivAt (fun s : ℝ => 3 / 2 + (1 / 2 : ℝ) * ((κ + s • v) 0 - 1) ^ 2)
        ((1 / 2 : ℝ) * (2 * ((κ + t • v) 0 - 1) ^ (2 - 1) * v 0)) t :=
      hmul.const_add (3 / 2)
    convert hadd using 1
    · funext s
      ring
    · have h21 : ((κ + t • v) 0 - 1) ^ (2 - 1) = ((κ + t • v) 0 - 1) := by
        rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
      rw [h21]
      ring
  hasLineDeriv2 := by
    intro κ v t
    simp only [Fin.sum_univ_one]
    show HasDerivAt (fun s : ℝ => ((κ + s • v) 0 - 1) * v 0) ((v 0) ^ 2) t
    have h1 : HasDerivAt (fun s : ℝ => s * v 0) (v 0) t := by
      simpa using (hasDerivAt_id t).mul_const (v 0)
    have hlin : HasDerivAt (fun s : ℝ => (κ 0 - 1) + s * v 0) (v 0) t := by
      simpa using h1.const_add (κ 0 - 1)
    have hfun1 : (fun s : ℝ => (κ + s • v) 0 - 1) = fun s : ℝ => (κ 0 - 1) + s * v 0 := by
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hfun1] at hlin
    have key : HasDerivAt (fun s : ℝ => ((κ + s • v) 0 - 1) * v 0)
        ((v 0) * v 0) t := hlin.mul_const (v 0)
    convert key using 1
    ring

/-- Concrete bridged adiabatic-connection path with moving minimizer.
States are `ℝ`, the model energy is
`energyAt P λ ψ = λ·(ψ²/2 + 2) − λ²·ψ = (λ/2)(ψ − λ)² + 2λ − λ³/2`,
so `groundState λ = λ` is the admissible minimizer for every `λ ∈ [0, 1]`,
the density is trivially fixed (`Density := Unit`), and with `U[ρ] = 0` the
integrand `W_λ = ⟨Ψ_λ|V_ee|Ψ_λ⟩` is `λ²/2 + 2` (continuous, hence
integrable).  At `λ = 1` the energy is `ψ ↦ (ψ − 1)²/2 + 3/2`, exactly
`shiftModel.E` pulled back along `κ ↦ κ₀`. -/
noncomputable def shiftPath : ChemLean.ACHYB.AdiabaticConnectionPath where
  State := ℝ
  Density := Unit
  densityOf := fun _ => ()
  admissible := fun _ => True
  kineticExpectation := fun _ => 0
  eeInteractionExpectation := fun ψ => ψ ^ 2 / 2 + 2
  externalPotential := fun lam ψ => -(lam * lam * ψ)
  referenceDensity := ()
  groundState := fun lam => lam
  groundState_admissible := fun _ _ => trivial
  density_fixed := fun _ _ => rfl
  groundState_minimizes := by
    intro lam hlam ψ _
    have hl : (0 : ℝ) ≤ lam := hlam.1
    have hnn : 0 ≤ lam * (ψ - lam) ^ 2 := mul_nonneg hl (sq_nonneg _)
    change (0 : ℝ) + lam * (lam ^ 2 / 2 + 2) + -(lam * lam * lam) ≤
      (0 : ℝ) + lam * (ψ ^ 2 / 2 + 2) + -(lam * lam * ψ)
    nlinarith
  hartreeEnergy := 0
  integrability_W := by
    have hcont : Continuous (fun lam : ℝ => lam ^ 2 / 2 + 2 - 0) := by
      continuity
    exact hcont.intervalIntegrable 0 1

end ChemRelation
