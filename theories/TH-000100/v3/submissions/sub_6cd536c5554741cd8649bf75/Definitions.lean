import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Tactic

/-!
# Strickler–Berg integrated absorption–emission relation (card `TH-000100`)

Definitions for the wavenumber form of the Strickler–Berg relation

$$k_r=\tau_0^{-1}=\kappa\,n^2\,\langle\tilde\nu_f^{-3}\rangle_{Av}^{-1}\,(g_l/g_u)\int\varepsilon(\tilde\nu)\,d\ln\tilde\nu ,$$

with $\kappa = 2.880\times10^{-9}$ in the standard convention (decadic molar extinction
coefficient in $\mathrm{L\,mol^{-1}\,cm^{-1}}$, wavenumber in $\mathrm{cm^{-1}}$, $k_r$ in
$\mathrm{s^{-1}}$) and the inverse-cube spectral average

$$\langle\tilde\nu_f^{-3}\rangle_{Av}=\frac{\int\tilde\nu^{-3}F(\tilde\nu)\,d\tilde\nu}
{\int F(\tilde\nu)\,d\tilde\nu}.$$

A broad vibronic band is represented by finitely many components `i : Fin N` with positive
wavenumbers `nu i`, spectral weights `F i` (the normalized emission shape, sampled on the
components) and per-component contributions `eps i` to the band integral
$\int\varepsilon(\tilde\nu)\,d\ln\tilde\nu$.  Under this quadrature the two band integrals become
the finite sums below; the card's integrals are recovered as the refinement limit.  Nothing about
the continuous band is assumed beyond the existence of such a quadrature.
-/

namespace SB

open scoped BigOperators

/-! ## The numerical prefactor and the unit convention -/

/-- The Strickler–Berg numerical prefactor $2.880\times10^{-9}$ of the wavenumber form
(decadic molar extinction coefficient in $\mathrm{L\,mol^{-1}\,cm^{-1}}$, wavenumber in
$\mathrm{cm^{-1}}$, rate in $\mathrm{s^{-1}}$). -/
noncomputable def kappaSB : ℝ := 288 / 100000000000

/-- The prefactor is the rational number $288/10^{11}$, i.e. $2.88\times10^{-9}$. -/
theorem kappaSB_eq : kappaSB = 288 / 100000000000 := rfl

theorem kappaSB_pos : 0 < kappaSB := by
  unfold kappaSB; norm_num

theorem kappaSB_ne_zero : kappaSB ≠ 0 := ne_of_gt kappaSB_pos

theorem kappaSB_lt_one : kappaSB < 1 := by
  unfold kappaSB; norm_num

/-- Unit and reference-state convention of the relation, reusing the shared kernel type
`ChemLean.Kernel.QuantityConvention`. -/
def sbConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "k_r"
    unit := "s^-1"
    reference :=
      "decadic molar extinction coefficient in L mol^-1 cm^-1, wavenumber in cm^-1, \
       n^2 refractive-index (local-field) convention, radiative lifetime tau_0 = 1/k_r" }

/-- The wavenumber unit $\mathrm{cm^{-1}}$, taken from the shared kernel (`SIUnit.invCentimeter`,
whose conversion factor to coherent SI is $100$). -/
def wavenumberUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.wavenumber :=
  ChemLean.Kernel.SIUnit.invCentimeter

/-- The rate unit $\mathrm{s^{-1}}$, taken from the shared kernel (`SIUnit.hertz`). -/
def rateUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.frequency :=
  ChemLean.Kernel.SIUnit.hertz

/-- The kernel dimension of the wavenumber is $L^{-1}$, the dimension carried by the
$\mathrm{cm^{-1}}$ convention of the card. -/
theorem wavenumberUnit_dim :
    ChemLean.Kernel.Dimension.wavenumber = ⟨-1, 0, 0, 0, 0, 0, 0⟩ := rfl

/-- The kernel conversion factor of $\mathrm{cm^{-1}}$ to coherent SI ($\mathrm{m^{-1}}$) is
$100$; this is the factor behind the card's "wavenumber in $\mathrm{cm^{-1}}$" convention. -/
theorem wavenumberUnit_toSI : wavenumberUnit.toSI = 100 := rfl

/-! ## Band model: wavenumbers, shape and band integral -/

/-- The components of a vibronic band have strictly positive wavenumbers
(in $\mathrm{cm^{-1}}$ in the stated convention). -/
def BandWavenumbers {N : ℕ} (nu : Fin N → ℝ) : Prop := ∀ i, 0 < nu i

/-- Spectral (emission-shape) weights are admissible when they are nonnegative and have a
positive total weight; the card's normalized shape is the special case of total weight one. -/
def ShapeWeights {N : ℕ} (F : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ F i) ∧ 0 < ∑ i, F i

/-- Total shape weight $\int F$ (the denominator of the card's spectral average). -/
noncomputable def shapeSum {N : ℕ} (F : Fin N → ℝ) : ℝ := ∑ i, F i

/-- The card's inverse-cube spectral average
$\langle\tilde\nu_f^{-3}\rangle_{Av}=\int\tilde\nu^{-3}F\,d\tilde\nu/\int F\,d\tilde\nu$,
in band quadrature form: the shape-weighted mean of $\tilde\nu_i^{-3}$. -/
noncomputable def avgInvCube {N : ℕ} (nu F : Fin N → ℝ) : ℝ :=
  (∑ i, F i / (nu i) ^ 3) / ∑ i, F i

/-- The single-line value $\tilde\nu^{-3}$ of the spectral average (a one-component band). -/
noncomputable def singleLineAvg (nut : ℝ) : ℝ := (nut ^ 3)⁻¹

/-- The band integral $\int\varepsilon(\tilde\nu)\,d\ln\tilde\nu$, in quadrature form: the sum of
the per-component contributions `eps i`. -/
noncomputable def integratedAbsorption {N : ℕ} (eps : Fin N → ℝ) : ℝ := ∑ i, eps i

/-- The degeneracy ratio $g_l/g_u$ of the lower and upper electronic states. -/
noncomputable def degeneracyRatio (gl gu : ℝ) : ℝ := gl / gu

/-- The radiative rate of the card:
$k_r=\kappa n^2\langle\tilde\nu_f^{-3}\rangle_{Av}^{-1}(g_l/g_u)\int\varepsilon\,d\ln\tilde\nu$. -/
noncomputable def sbRate (kappa n gl gu avgCubed integratedAbs : ℝ) : ℝ :=
  kappa * n ^ 2 * avgCubed⁻¹ * (gl / gu) * integratedAbs

/-- The Strickler–Berg rate of a band, obtained by feeding the band's spectral average and its
integrated absorption into the card's formula. -/
noncomputable def bandRate {N : ℕ} (kappa n gl gu : ℝ) (nu F eps : Fin N → ℝ) : ℝ :=
  sbRate kappa n gl gu (avgInvCube nu F) (integratedAbsorption eps)

/-- The radiative rate of a single vibronic line of wavenumber `nut` and band integral `eps`:
the $N=1$ instance of the card's formula, whose spectral average is $\tilde\nu^{-3}$, so that
$\langle\tilde\nu_f^{-3}\rangle_{Av}^{-1}=\tilde\nu^3$. -/
noncomputable def lineRate (kappa n gl gu eps nut : ℝ) : ℝ :=
  kappa * n ^ 2 * (gl / gu) * eps * nut ^ 3

/-- Constant-electronic-transition-moment emission shape: weights proportional to
$\tilde\nu_i^3$.  For a band whose components share one electronic transition moment the
per-line radiative rate is $A_i\propto\tilde\nu_i^3$, so the emitted photon distribution over
the band is proportional to $\tilde\nu_i^3$; this is the shape for which the card's average is
built. -/
noncomputable def constMomentShape {N : ℕ} (nu : Fin N → ℝ) : Fin N → ℝ :=
  fun i => (nu i) ^ 3 / ∑ j, (nu j) ^ 3

/-- The card's "approximately nuclear-coordinate-independent transition moment" hypothesis at
band level: every vibronic component carries the same contribution `g` to the band integral
$\int\varepsilon\,d\ln\tilde\nu$, i.e. the same $|\mu|^2$. -/
def ConstantTransitionMoment {N : ℕ} (eps : Fin N → ℝ) : Prop := ∃ g : ℝ, ∀ i, eps i = g

/-! ## Lifetimes and the nonradiative channel -/

/-- Radiative lifetime $\tau_0=k_r^{-1}$. -/
noncomputable def radiativeLifetime (kr : ℝ) : ℝ := kr⁻¹

/-- Observed lifetime in the presence of a nonradiative channel,
$\tau=(k_r+k_{nr})^{-1}$. -/
noncomputable def observedLifetime (kr knr : ℝ) : ℝ := (kr + knr)⁻¹

/-- Fluorescence quantum yield $\Phi_f=k_r/(k_r+k_{nr})=k_r\tau$. -/
noncomputable def fluorescenceYield (kr knr : ℝ) : ℝ := kr / (kr + knr)

/-! ## A concrete two-component band -/

/-- A concrete two-component band with wavenumbers $20000$ and $25000\ \mathrm{cm^{-1}}$; it is
used for the non-triviality checks (the model class is inhabited, and the spectral average is not
the naive mean-wavenumber value). -/
def demoNu : Fin 2 → ℝ := ![20000, 25000]

end SB
