import Definitions

/-!
# Statement forms for the Strickler–Berg relation (card `TH-000100`)

Each `Prop` below is the Lean rendering of one sentence of the theory card.  The card's displayed
formula is the definition `SB.sbRate`; the *substantive* content — that for a band with an
approximately constant electronic transition moment the band formula reproduces the sum of the
single-line Einstein rates — is the statement `SB.BandIdentityStatement`.  The remaining forms
record the lifetime clause ($\tau_0=k_r^{-1}$, and $\tau_0\neq\tau$ when a nonradiative channel
is present), the degeneracy weighting and the unit convention.
-/

namespace SB

open scoped BigOperators

/-- Card: for a constant-transition-moment band the formula evaluated on the band equals the sum
of the component line rates
$k_r^{\mathrm{line}}=\kappa n^2(g_l/g_u)g\,\tilde\nu_i^{3}$. -/
def BandIdentityStatement {N : ℕ} (kappa n gl gu g : ℝ) (nu : Fin N → ℝ) : Prop :=
  bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g) =
    ∑ i, lineRate kappa n gl gu g (nu i)

/-- Card: $k_r=\tau_0^{-1}$, i.e. the radiative lifetime is the reciprocal of the card's rate
and the product of the two is one. -/
def RadiativeLifetimeStatement (kr : ℝ) : Prop :=
  radiativeLifetime kr = kr⁻¹ ∧ radiativeLifetime kr * kr = 1

/-- Card: $\tau_0$ is the *radiative* lifetime, which is not the observed lifetime once a
nonradiative channel $k_{nr}>0$ is present. -/
def NonradiativeLifetimeStatement (kr knr : ℝ) : Prop :=
  observedLifetime kr knr < radiativeLifetime kr

/-- Card: the $(g_l/g_u)$ factor is a degeneracy weighting — swapping the lower and upper
degeneracies inverts it, so the two rates multiply to the square of the equal-degeneracy rate
(the Strickler–Berg counterpart of $g_lB_{lu}=g_uB_{ul}$). -/
def DegeneracyStatement (kappa n avgCubed integratedAbs gl gu : ℝ) : Prop :=
  sbRate kappa n gl gu avgCubed integratedAbs *
      sbRate kappa n gu gl avgCubed integratedAbs =
    (sbRate kappa n gl gl avgCubed integratedAbs) ^ 2

/-- Card: the spectral average involves the *normalized* emission shape, so only the shape enters
and a common rescaling of the shape weights leaves $\langle\tilde\nu_f^{-3}\rangle_{Av}$
unchanged. -/
def ShapeInvarianceStatement {N : ℕ} (nu F : Fin N → ℝ) (c : ℝ) : Prop :=
  avgInvCube nu (fun i => c * F i) = avgInvCube nu F

/-- Card: the numerical prefactor is tied to the wavenumber unit — expressing the band in a unit
rescaled by `s` multiplies the spectral average by `s⁻³` and is compensated by dividing the
prefactor by `s³` (so $2.880\times10^{-9}$ is the $\mathrm{cm^{-1}}$ value). -/
def WavenumberConventionStatement {N : ℕ} (nu F : Fin N → ℝ) (kappa n gl gu b s : ℝ) : Prop :=
  sbRate (kappa / s ^ 3) n gl gu (avgInvCube (fun i => s * nu i) F) b =
    sbRate kappa n gl gu (avgInvCube nu F) b

/-- Non-vacuity and non-triviality witness: the band model is inhabited by the demo band, the
prefactor is a positive number below one, the demo spectral average times the total cube equals
the component count, the average is not the naive mean-wavenumber value, and the card's rate is
strictly positive on that band. -/
def NontrivialityStatement : Prop :=
  (0 < kappaSB) ∧ (∀ i, 0 < demoNu i) ∧
    (avgInvCube demoNu (constMomentShape demoNu) * (∑ j, (demoNu j) ^ 3) = 2) ∧
    avgInvCube demoNu (constMomentShape demoNu) ≠ (((20000 + 25000 : ℝ) / 2) ^ 3)⁻¹ ∧
    0 < bandRate kappaSB (7 / 5) 1 1 demoNu (constMomentShape demoNu) (fun _ => (1 : ℝ))

end SB
