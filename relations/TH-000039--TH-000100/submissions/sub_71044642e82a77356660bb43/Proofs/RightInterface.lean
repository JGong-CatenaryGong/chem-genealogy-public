/-
  Interface copy of the accepted right theory TH-000100 v3
  "Strickler–Berg Integrated Absorption–Emission Relation"
  (Strickler–Berg积分吸收-发射关系)
  submission sub_6cd536c5554741cd8649bf75,
  repo commit 80575c08754ca9a5d4da24fa1fb715c539593f7c.

  Declaration names, signatures and proofs are copied verbatim from the accepted
  artifact.  Only the module imports are consolidated: the accepted files
  `Definitions.lean`, `Statements.lean`, `Proofs/Basic.lean`, `Proofs/Main.lean`
  and `Theory.lean` are merged here so that this relation package can import the
  right endpoint without the duplicate module name `Theory`.

  source: theory_no = TH-000100, version = 3,
          submission_id = sub_6cd536c5554741cd8649bf75
  已接受右端理论 TH-000100 v3（提交 sub_6cd536c5554741cd8649bf75）的接口副本。
  声明名、签名与证明文本逐字保留；仅合并模块导入。
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases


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


/-!
# Basic lemmas for the Strickler–Berg relation (card `TH-000100`)

Sum manipulations for the band quadrature, positivity of the spectral average, and the
constant-transition-moment shape.
-/

namespace SB

open scoped BigOperators

/-! ## Definitional readings -/

/-- The card's displayed formula, definitionally: this is the shape in which the relation is
written in the theory card, recorded so that the mapping card-formula $\leftrightarrow$
`SB.sbRate` is explicit. -/
theorem sbRate_expanded (kappa n gl gu avgCubed integratedAbs : ℝ) :
    sbRate kappa n gl gu avgCubed integratedAbs =
      kappa * n ^ 2 * avgCubed⁻¹ * (gl / gu) * integratedAbs := rfl

/-- The band rate is the card's formula evaluated on the band's spectral average and band
integral (definitional reading of `SB.bandRate`). -/
theorem bandRate_expanded {N : ℕ} (kappa n gl gu : ℝ) (nu F eps : Fin N → ℝ) :
    bandRate kappa n gl gu nu F eps =
      kappa * n ^ 2 * (avgInvCube nu F)⁻¹ * (gl / gu) * integratedAbsorption eps := rfl

/-- The single-line spectral average is $\tilde\nu^{-3}$. -/
theorem singleLineAvg_eq (nut : ℝ) : singleLineAvg nut = (nut ^ 3)⁻¹ := rfl

/-! ## The integrated absorption of a constant-moment band -/

/-- Total band integral of a band whose `N` components each contribute `g`. -/
theorem integratedAbsorption_const {N : ℕ} (g : ℝ) :
    integratedAbsorption (fun _ : Fin N => g) = (N : ℝ) * g := by
  unfold integratedAbsorption
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## The constant-transition-moment shape -/

/-- The band total weight $\sum_j\tilde\nu_j^{3}$ of a nonempty band with positive wavenumbers is
positive. -/
theorem sum_cube_pos {N : ℕ} (hN : 0 < N) {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) :
    0 < ∑ j, (nu j) ^ 3 := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun j _ => by have := hnu j; positivity) Finset.univ_nonempty

/-- The constant-moment shape has strictly positive weights. -/
theorem constMomentShape_pos {N : ℕ} {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) (i : Fin N) :
    0 < constMomentShape nu i := by
  haveI : Nonempty (Fin N) := ⟨i⟩
  have hS : 0 < ∑ j, (nu j) ^ 3 :=
    Finset.sum_pos (fun j _ => by have := hnu j; positivity) Finset.univ_nonempty
  unfold constMomentShape
  have h := hnu i
  exact div_pos (by positivity) hS

/-- The constant-moment shape has nonnegative weights. -/
theorem constMomentShape_nonneg {N : ℕ} {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) (i : Fin N) :
    0 ≤ constMomentShape nu i :=
  le_of_lt (constMomentShape_pos hnu i)

/-- The constant-moment shape is normalized: its weights sum to one. -/
theorem constMomentShape_sum {N : ℕ} (hN : 0 < N) {nu : Fin N → ℝ} (hnu : ∀ i, 0 < nu i) :
    (∑ i, constMomentShape nu i) = 1 := by
  have hS : (∑ j, (nu j) ^ 3) ≠ 0 := ne_of_gt (sum_cube_pos hN hnu)
  unfold constMomentShape
  rw [← Finset.sum_div]
  exact div_self hS

/-- The numerator of the spectral average for the constant-moment shape:
$\sum_i F_i\tilde\nu_i^{-3}=N/\sum_j\tilde\nu_j^{3}$. -/
theorem sum_constMomentShape_div_cube {N : ℕ} (hN : 0 < N) {nu : Fin N → ℝ}
    (hnu : ∀ i, 0 < nu i) :
    (∑ i, constMomentShape nu i / (nu i) ^ 3) = (N : ℝ) / (∑ j, (nu j) ^ 3) := by
  have hS : (∑ j, (nu j) ^ 3) ≠ 0 := ne_of_gt (sum_cube_pos hN hnu)
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      constMomentShape nu i / (nu i) ^ 3 = 1 / (∑ j, (nu j) ^ 3) := by
    intro i _
    have hi : nu i ≠ 0 := ne_of_gt (hnu i)
    unfold constMomentShape
    field_simp
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The card's inverse-cube spectral average for the constant-moment shape evaluates to
$\langle\tilde\nu_f^{-3}\rangle_{Av}=N/\sum_j\tilde\nu_j^{3}$. -/
theorem avgInvCube_constMomentShape {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) :
    avgInvCube nu (constMomentShape nu) = (N : ℝ) / (∑ j, (nu j) ^ 3) := by
  unfold avgInvCube
  rw [sum_constMomentShape_div_cube hN hnu, constMomentShape_sum hN hnu]
  ring

/-- Reciprocating the spectral average of the constant-moment shape gives
$\sum_j\tilde\nu_j^{3}/N$; this is the factor by which the card's formula converts the band
integral into the summed line rates. -/
theorem avgInvCube_constMomentShape_inv {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) :
    (avgInvCube nu (constMomentShape nu))⁻¹ = (∑ j, (nu j) ^ 3) / (N : ℝ) := by
  rw [avgInvCube_constMomentShape hN nu hnu, inv_div]

/-! ## Positivity of the spectral average -/

/-- The spectral average of a band with positive weights and positive wavenumbers is positive. -/
theorem avgInvCube_pos {N : ℕ} (hN : 0 < N) {nu F : Fin N → ℝ}
    (hnu : ∀ i, 0 < nu i) (hF : ∀ i, 0 < F i) : 0 < avgInvCube nu F := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold avgInvCube
  refine div_pos ?_ ?_
  · exact Finset.sum_pos (fun i _ => by have := hnu i; have := hF i; positivity)
      Finset.univ_nonempty
  · exact Finset.sum_pos (fun i _ => hF i) Finset.univ_nonempty

/-- The denominator $\int F$ of the spectral average is positive for admissible shapes. -/
theorem shapeSum_pos {N : ℕ} (hN : 0 < N) {F : Fin N → ℝ} (hF : ∀ i, 0 < F i) :
    0 < shapeSum F := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold shapeSum
  exact Finset.sum_pos (fun i _ => hF i) Finset.univ_nonempty

/-! ## Invariance under rescaling of the shape -/

/-- Only the *shape* matters: rescaling all spectral weights by a nonzero constant leaves the
card's inverse-cube average unchanged.  In particular the normalization of $F$ is irrelevant,
as the card's ratio form already indicates. -/
theorem avgInvCube_smul {N : ℕ} (nu F : Fin N → ℝ) (c : ℝ) (hc : c ≠ 0) :
    avgInvCube nu (fun i => c * F i) = avgInvCube nu F := by
  unfold avgInvCube
  have hnum : (∑ i, c * F i / (nu i) ^ 3) = c * ∑ i, F i / (nu i) ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hden : (∑ i, c * F i) = c * ∑ i, F i := by rw [Finset.mul_sum]
  rw [hnum, hden]
  by_cases hB : (∑ i, F i) = 0
  · rw [hB, mul_zero, div_zero, div_zero]
  · field_simp [hB, hc]

/-- The inverse-cube spectral average is covariant under a rescaling of all wavenumbers:
$\langle(s\tilde\nu)^{-3}\rangle_{Av}=s^{-3}\langle\tilde\nu^{-3}\rangle_{Av}$.  This is the
identity behind the card's "wavenumber in $\mathrm{cm^{-1}}$" convention: expressing the same
band in $\mathrm{m^{-1}}$ multiplies the average by $10^{-6}$. -/
theorem avgInvCube_scale {N : ℕ} (nu F : Fin N → ℝ) (s : ℝ) (hnu : ∀ i, 0 < nu i) :
    avgInvCube (fun i => s * nu i) F = (s ^ 3)⁻¹ * avgInvCube nu F := by
  unfold avgInvCube
  have hterm : ∀ i : Fin N, F i / (s * nu i) ^ 3 = (s ^ 3)⁻¹ * (F i / (nu i) ^ 3) := by
    intro i
    have hi : nu i ≠ 0 := ne_of_gt (hnu i)
    field_simp
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  ring

/-- The demo band has positive wavenumbers. -/
theorem demoNu_pos : ∀ i, 0 < demoNu i := by
  intro i
  fin_cases i <;> norm_num [demoNu]

end SB


/-!
# Main results for the Strickler–Berg relation (card `TH-000100`)

The substantive content of the card is the passage from the *band* to the *lines*: for a band
whose vibronic components share one electronic transition moment — the card's "approximately
nuclear-coordinate-independent transition moment" — the integrated absorption of every component
is the same (`SB.ConstantTransitionMoment`) and the normalized emission shape is proportional to
$\tilde\nu^3$ (`SB.constMomentShape`).  Under these two hypotheses the card's band formula
returns exactly the sum of the single-line radiative rates, i.e. the Einstein absorption–emission
connection is transported to the whole vibronic band.  The remaining theorems record the lifetime
content of the card ($\tau_0=k_r^{-1}$, $\tau\ne\tau_0$ in the presence of a nonradiative
channel), the degeneracy weighting, and the scaling of $k_r$ in $n$, in
$\int\varepsilon\,d\ln\tilde\nu$ and in $\langle\tilde\nu_f^{-3}\rangle_{Av}$.
-/

namespace SB

open scoped BigOperators

/-! ## The band identity: card formula on a band = sum of line rates -/

/-- **Constant-moment band identity (constant per-line band integral `g`).**
For a band of `N ≥ 1` components with positive wavenumbers, all carrying the same band integral
`g`, the card's band formula built from the inverse-cube spectral average of the
constant-transition-moment shape equals the sum of the single-line rates
$k_r^{\mathrm{line}}=\kappa n^2(g_l/g_u)g\,\tilde\nu_i^{3}$. -/
theorem bandRate_eq_sum_lineRates_constFun {N : ℕ} (hN : 0 < N)
    (nu : Fin N → ℝ) (hnu : ∀ i, 0 < nu i) (kappa n gl gu g : ℝ) :
    bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)
      = ∑ i, lineRate kappa n gl gu g (nu i) := by
  have hS : 0 < ∑ j, (nu j) ^ 3 := sum_cube_pos hN hnu
  unfold bandRate sbRate lineRate
  rw [avgInvCube_constMomentShape_inv hN nu hnu, integratedAbsorption_const]
  rw [← Finset.mul_sum]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hS' : (∑ j, (nu j) ^ 3) ≠ 0 := ne_of_gt hS
  field_simp

/-- **Constant-moment band identity (card form).**
If every vibronic component carries the same band integral — the card's approximately constant
electronic transition moment, `SB.ConstantTransitionMoment eps` — then the card's formula
evaluated on the band equals the sum of the component line rates. -/
theorem bandRate_eq_sum_lineRates {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) (eps : Fin N → ℝ) (hmoment : ConstantTransitionMoment eps)
    (kappa n gl gu : ℝ) :
    bandRate kappa n gl gu nu (constMomentShape nu) eps
      = ∑ i, lineRate kappa n gl gu (eps i) (nu i) := by
  obtain ⟨g, hg⟩ := hmoment
  have heps : eps = fun _ => g := funext hg
  subst heps
  exact bandRate_eq_sum_lineRates_constFun hN nu hnu kappa n gl gu g

/-- The card's single-line rate is the $N=1$ instance of the card's band formula: for one
component the inverse-cube average is $\tilde\nu^{-3}$, whose reciprocal is $\tilde\nu^{3}$. -/
theorem lineRate_eq_sbRate_singleLine (kappa n gl gu eps nut : ℝ) :
    lineRate kappa n gl gu eps nut = sbRate kappa n gl gu (singleLineAvg nut) eps := by
  unfold lineRate sbRate singleLineAvg
  rw [inv_inv]
  ring

/-! ## Positivity of the card's rate -/

/-- The card's rate is strictly positive when the prefactor, the refractive index, the
degeneracies, the spectral average and the band integral are all positive. -/
theorem sbRate_pos {kappa n gl gu avgCubed integratedAbs : ℝ} (hκ : 0 < kappa) (hn : 0 < n)
    (hgl : 0 < gl) (hgu : 0 < gu) (ha : 0 < avgCubed) (hb : 0 < integratedAbs) :
    0 < sbRate kappa n gl gu avgCubed integratedAbs := by
  unfold sbRate
  have hn2 : 0 < n ^ 2 := by positivity
  have hainv : 0 < avgCubed⁻¹ := inv_pos.mpr ha
  exact mul_pos (mul_pos (mul_pos (mul_pos hκ hn2) hainv) (div_pos hgl hgu)) hb

/-- A band with positive component integrals and a positive constant-moment shape has a
strictly positive Strickler–Berg rate. -/
theorem bandRate_pos {N : ℕ} (hN : 0 < N) {nu eps : Fin N → ℝ} (hnu : ∀ i, 0 < nu i)
    (heps : ∀ i, 0 < eps i) {kappa n gl gu : ℝ} (hκ : 0 < kappa) (hn : 0 < n)
    (hgl : 0 < gl) (hgu : 0 < gu) :
    0 < bandRate kappa n gl gu nu (constMomentShape nu) eps := by
  have hF : ∀ i, 0 < constMomentShape nu i := fun i => constMomentShape_pos hnu i
  have ha : 0 < avgInvCube nu (constMomentShape nu) := avgInvCube_pos hN hnu hF
  have hb : 0 < integratedAbsorption eps := by
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    unfold integratedAbsorption
    exact Finset.sum_pos (fun i _ => heps i) Finset.univ_nonempty
  exact sbRate_pos hκ hn hgl hgu ha hb

/-! ## Radiative lifetime and the nonradiative channel -/

/-- $\tau_0=k_r^{-1}$ is the reciprocal of the rate. -/
theorem radiativeLifetime_mul_rate {kr : ℝ} (h : kr ≠ 0) :
    radiativeLifetime kr * kr = 1 := by
  unfold radiativeLifetime
  exact inv_mul_cancel₀ h

/-- A positive rate gives a positive radiative lifetime. -/
theorem radiativeLifetime_pos {kr : ℝ} (h : 0 < kr) : 0 < radiativeLifetime kr := by
  unfold radiativeLifetime
  exact inv_pos.mpr h

/-- **The card's caveat**: with a nonradiative channel ($k_{nr}>0$) the observed lifetime
$\tau=(k_r+k_{nr})^{-1}$ is strictly shorter than the radiative lifetime $\tau_0=k_r^{-1}$. -/
theorem observedLifetime_lt_radiativeLifetime {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    observedLifetime kr knr < radiativeLifetime kr := by
  unfold observedLifetime radiativeLifetime
  have h1 : 0 < kr + knr := by linarith
  rw [inv_lt_inv₀ h1 hkr]
  linarith

/-- The observed lifetime equals the radiative lifetime exactly when there is no nonradiative
channel. -/
theorem observedLifetime_eq_radiativeLifetime_iff {kr : ℝ} (hkr : 0 < kr) (knr : ℝ) :
    observedLifetime kr knr = radiativeLifetime kr ↔ knr = 0 := by
  unfold observedLifetime radiativeLifetime
  constructor
  · intro h
    have hk0 : kr ≠ 0 := ne_of_gt hkr
    rcases eq_or_ne (kr + knr) 0 with h0 | h0
    · rw [h0, inv_zero] at h
      exact absurd h.symm (ne_of_gt (inv_pos.mpr hkr))
    · field_simp [h0, hk0] at h
      linarith
  · intro h
    rw [h]
    ring

/-- The fluorescence quantum yield $\Phi_f=k_r/(k_r+k_{nr})$ is positive. -/
theorem fluorescenceYield_pos {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    0 < fluorescenceYield kr knr := by
  unfold fluorescenceYield
  exact div_pos hkr (by linarith)

/-- With a nonradiative channel the fluorescence quantum yield is strictly below one. -/
theorem fluorescenceYield_lt_one {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    fluorescenceYield kr knr < 1 := by
  unfold fluorescenceYield
  rw [div_lt_one (by linarith)]
  linarith

/-- $\Phi_f=k_r\tau$: the yield is the rate times the observed lifetime. -/
theorem fluorescenceYield_eq_rate_mul_lifetime {kr knr : ℝ} (h : kr + knr ≠ 0) :
    fluorescenceYield kr knr = kr * observedLifetime kr knr := by
  unfold fluorescenceYield observedLifetime
  field_simp

/-! ## Degeneracy weighting -/

/-- The degeneracy factor and its reciprocal multiply to one: $g_l/g_u$ and $g_u/g_l$ are
reciprocal pairs. -/
theorem degeneracyRatio_mul_swap {gl gu : ℝ} (hgl : gl ≠ 0) (hgu : gu ≠ 0) :
    degeneracyRatio gl gu * degeneracyRatio gu gl = 1 := by
  unfold degeneracyRatio
  field_simp

/-- **Degeneracy reciprocity of the card's rate.**  Swapping the lower and upper degeneracies
inverts the degeneracy factor, so the two rates multiply to the square of the equal-degeneracy
rate.  This is the Strickler–Berg counterpart of the degeneracy-weighted Einstein detailed
balance $g_lB_{lu}=g_uB_{ul}$. -/
theorem sbRate_degeneracy_swap {kappa n avgCubed integratedAbs gl gu : ℝ}
    (hgl : gl ≠ 0) (hgu : gu ≠ 0) :
    sbRate kappa n gl gu avgCubed integratedAbs *
        sbRate kappa n gu gl avgCubed integratedAbs
      = (sbRate kappa n gl gl avgCubed integratedAbs) ^ 2 := by
  unfold sbRate
  field_simp

/-! ## Scaling and monotonicity -/

/-- The rate is quadratic in the refractive index: doubling $n$ multiplies $k_r$ by four. -/
theorem sbRate_two_mul_n (kappa n gl gu avgCubed integratedAbs : ℝ) :
    sbRate kappa (2 * n) gl gu avgCubed integratedAbs =
      4 * sbRate kappa n gl gu avgCubed integratedAbs := by
  unfold sbRate
  ring

/-- The rate is additive in the integrated absorption: two overlapping bands contribute the sum
of their rates (the $k_r\propto\int\varepsilon\,d\ln\tilde\nu$ half of the relation). -/
theorem sbRate_add_integrated (kappa n gl gu avgCubed b₁ b₂ : ℝ) :
    sbRate kappa n gl gu avgCubed (b₁ + b₂) =
      sbRate kappa n gl gu avgCubed b₁ + sbRate kappa n gl gu avgCubed b₂ := by
  unfold sbRate
  ring

/-- The rate is inversely proportional to the inverse-cube spectral average: a band whose
$\langle\tilde\nu_f^{-3}\rangle_{Av}$ is larger (redder emission) has a smaller radiative rate. -/
theorem sbRate_antitone_avgCubed {kappa n gl gu b a₁ a₂ : ℝ} (hκ : 0 < kappa) (hn : 0 < n)
    (hgl : 0 < gl) (hgu : 0 < gu) (hb : 0 < b) (h₁ : 0 < a₁) (h₁₂ : a₁ < a₂) :
    sbRate kappa n gl gu a₂ b < sbRate kappa n gl gu a₁ b := by
  have h₂ : 0 < a₂ := lt_trans h₁ h₁₂
  have hC : 0 < kappa * n ^ 2 * (gl / gu) * b := by
    have hn2 : 0 < n ^ 2 := by positivity
    have hratio : 0 < gl / gu := div_pos hgl hgu
    exact mul_pos (mul_pos (mul_pos hκ hn2) hratio) hb
  have hinv : a₂⁻¹ < a₁⁻¹ := (inv_lt_inv₀ h₂ h₁).mpr h₁₂
  have h₂' : sbRate kappa n gl gu a₂ b = (kappa * n ^ 2 * (gl / gu) * b) * a₂⁻¹ := by
    unfold sbRate; ring
  have h₁' : sbRate kappa n gl gu a₁ b = (kappa * n ^ 2 * (gl / gu) * b) * a₁⁻¹ := by
    unfold sbRate; ring
  rw [h₂', h₁']
  exact mul_lt_mul_of_pos_left hinv hC

/-! ## Wavenumber-unit covariance of the prefactor -/

/-- **Wavenumber-rescaling covariance of the card's rate.**  If all wavenumbers are rescaled by
`s ≠ 0` (e.g. $\mathrm{cm^{-1}}\to\mathrm{m^{-1}}$, $s=100$) the spectral average is multiplied
by `s⁻³`, and the card's rate is unchanged provided the numerical prefactor is divided by `s³`.
This is the precise content of the card's statement that the prefactor $2.880\times10^{-9}$
belongs to the $\mathrm{cm^{-1}}$ convention: in $\mathrm{m^{-1}}$ the same relation carries
$2.880\times10^{-15}$. -/
theorem sbRate_wavenumber_rescale {N : ℕ} (nu F : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    (kappa n gl gu b s : ℝ) (hs : s ≠ 0) :
    sbRate (kappa / s ^ 3) n gl gu (avgInvCube (fun i => s * nu i) F) b
      = sbRate kappa n gl gu (avgInvCube nu F) b := by
  rw [avgInvCube_scale nu F s hnu]
  unfold sbRate
  field_simp

/-! ## The card-level assembled statement -/

/-- **Card `TH-000100`, assembled.**  For a constant-transition-moment band with positive
component band integrals, positive wavenumbers, positive refractive index, positive degeneracies
and a nonradiative channel: (i) the card's rate is positive, (ii) it equals the sum of the
component line rates, (iii) $\tau_0 k_r=1$, (iv) $\tau<\tau_0$, and (v) $\Phi_f<1$. -/
theorem sb_card_assembled {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    {g kappa n gl gu knr : ℝ} (hg : 0 < g) (hκ : 0 < kappa) (hn : 0 < n) (hgl : 0 < gl)
    (hgu : 0 < gu) (hknr : 0 < knr) :
    0 < bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g) ∧
      bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g) =
        ∑ i, lineRate kappa n gl gu g (nu i) ∧
      radiativeLifetime (bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)) *
          bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g) = 1 ∧
      observedLifetime (bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)) knr <
          radiativeLifetime (bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)) ∧
      fluorescenceYield (bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)) knr < 1 := by
  have hpos : 0 < bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g) :=
    bandRate_pos hN hnu (fun _ => hg) hκ hn hgl hgu
  exact ⟨hpos, bandRate_eq_sum_lineRates_constFun hN nu hnu kappa n gl gu g,
    radiativeLifetime_mul_rate (ne_of_gt hpos),
    observedLifetime_lt_radiativeLifetime hpos hknr,
    fluorescenceYield_lt_one hpos hknr⟩

/-! ## A concrete two-line band -/

/-- The spectral average of the demo band in closed form. -/
theorem demo_avgInvCube :
    avgInvCube demoNu (constMomentShape demoNu) = 2 / (20000 ^ 3 + 25000 ^ 3) := by
  rw [avgInvCube_constMomentShape (by norm_num : 0 < 2) demoNu demoNu_pos]
  norm_num [demoNu, Fin.sum_univ_two]

/-- The inverse-cube spectral average is **not** the naive value at the mean wavenumber: the
harmonic-type average demanded by the card differs from $\tilde\nu_{\mathrm{mean}}^{-3}$, so the
band average carries genuine content. -/
theorem demo_avgInvCube_ne_naive :
    avgInvCube demoNu (constMomentShape demoNu) ≠ (((20000 + 25000 : ℝ) / 2) ^ 3)⁻¹ := by
  rw [demo_avgInvCube]
  norm_num

/-- The spectral average really depends on the shape: the flat (unweighted) sampling and the
constant-transition-moment sampling of the same band give different averages.  Hence the card's
assumption of an (approximately) constant transition moment is a substantive restriction, not a
convention: the band identity `SB.bandRate_eq_sum_lineRates_constFun` is proved for the
$\tilde\nu^3$ shape only. -/
theorem demo_flat_ne_constMomentShape :
    avgInvCube demoNu (fun _ => (1 : ℝ)) ≠ avgInvCube demoNu (constMomentShape demoNu) := by
  rw [demo_avgInvCube]
  norm_num [avgInvCube, demoNu, Fin.sum_univ_two]

/-- Non-vacuity and non-triviality of the theory: the band model is inhabited by the demo band,
the demo spectral average times the total cube is $2$ (the component count), the average differs
from the naive mean-wavenumber value, and the card's rate is strictly positive on that band. -/
theorem nontriviality :
    (0 < kappaSB) ∧ (∀ i, 0 < demoNu i) ∧
      (avgInvCube demoNu (constMomentShape demoNu) * (∑ j, (demoNu j) ^ 3) = 2) ∧
      avgInvCube demoNu (constMomentShape demoNu) ≠ (((20000 + 25000 : ℝ) / 2) ^ 3)⁻¹ ∧
      0 < bandRate kappaSB (7 / 5) 1 1 demoNu (constMomentShape demoNu) (fun _ => (1 : ℝ)) := by
  refine ⟨kappaSB_pos, demoNu_pos, ?_, demo_avgInvCube_ne_naive, ?_⟩
  · rw [demo_avgInvCube]
    have hS : (∑ j, (demoNu j) ^ 3) = (20000 : ℝ) ^ 3 + 25000 ^ 3 := by
      norm_num [demoNu, Fin.sum_univ_two]
    rw [hS]
    norm_num
  · exact bandRate_pos (by norm_num : 0 < 2) demoNu_pos (fun _ => by norm_num)
      kappaSB_pos (by norm_num) (by norm_num) (by norm_num)

end SB


/-!
# The Strickler–Berg integrated absorption–emission relation (card `TH-000100`)

Entry point of the formalization.  In the conventional wavenumber form the card reads

$$k_r=\tau_0^{-1}=\kappa\,n^2\,\langle\tilde\nu_f^{-3}\rangle_{Av}^{-1}\,(g_l/g_u)
\int\varepsilon(\tilde\nu)\,d\ln\tilde\nu,\qquad
\langle\tilde\nu_f^{-3}\rangle_{Av}=\frac{\int\tilde\nu^{-3}F\,d\tilde\nu}{\int F\,d\tilde\nu},$$

with $\kappa=2.880\times10^{-9}$ under the standard convention (decadic molar extinction
coefficient in $\mathrm{L\,mol^{-1}\,cm^{-1}}$, wavenumber in $\mathrm{cm^{-1}}$, $k_r$ in
$\mathrm{s^{-1}}$).

The displayed formula is the definition `SB.sbRate`.  Its substantive content is the band
identity `SB.bandRate_eq_sum_lineRates`: for a vibronic band whose components share one
electronic transition moment — the card's "approximately nuclear-coordinate-independent
transition moment" — the integrated absorption of every component is the same and the normalized
emission shape is proportional to $\tilde\nu^3$, and then the card's formula evaluated on the
band returns exactly the sum of the single-line Einstein rates
$k_r^{\mathrm{line}}=\kappa n^2(g_l/g_u)g\,\tilde\nu_i^{3}$.  This is the precise sense in which
the relation "extends Einstein's absorption–emission connection to broad vibronic bands".

The lifetime clause is `SB.observedLifetime_lt_radiativeLifetime`: $\tau_0=k_r^{-1}$ is the
*radiative* lifetime, strictly longer than the observed lifetime once a nonradiative channel
$k_{nr}>0$ is present; the two coincide iff $k_{nr}=0$
(`SB.observedLifetime_eq_radiativeLifetime_iff`).  The degeneracy factor is a genuine
$(g_l,g_u)$ weighting (`SB.sbRate_degeneracy_swap`), the spectral average depends only on the
*shape* of $F$ (`SB.avgInvCube_smul`), and the prefactor is tied to the $\mathrm{cm^{-1}}$
convention (`SB.sbRate_wavenumber_rescale`).
-/

namespace SB

open scoped BigOperators

/-- Card `TH-000100`, main clause: for a band of `N ≥ 1` components with positive wavenumbers
whose components carry the same band integral `g` (constant electronic transition moment), the
card's band formula equals the sum of the single-line rates. -/
theorem strickler_berg_theorem {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    (kappa n gl gu g : ℝ) : BandIdentityStatement kappa n gl gu g nu :=
  bandRate_eq_sum_lineRates_constFun hN nu hnu kappa n gl gu g

/-- Card `TH-000100`, assembled: the band identity together with (i) positivity of the card's
rate, (ii) $\tau_0k_r=1$, (iii) $\tau<\tau_0$ in the presence of a nonradiative channel and
(iv) $\Phi_f<1$. -/
theorem strickler_berg_theorem_assembled {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) {g kappa n gl gu knr : ℝ} (hg : 0 < g) (hκ : 0 < kappa)
    (hn : 0 < n) (hgl : 0 < gl) (hgu : 0 < gu) (hknr : 0 < knr) :
    BandIdentityStatement kappa n gl gu g nu ∧
      NonradiativeLifetimeStatement
          (bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)) knr ∧
        fluorescenceYield (bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)) knr < 1 ∧
          radiativeLifetime (bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g)) *
              bandRate kappa n gl gu nu (constMomentShape nu) (fun _ => g) = 1 := by
  obtain ⟨_hpos, hid, htau, hobs, hphi⟩ :=
    sb_card_assembled hN nu hnu hg hκ hn hgl hgu hknr
  exact ⟨hid, hobs, hphi, htau⟩

/-- Card `TH-000100`, degeneracy clause: the $(g_l/g_u)$ factor is a degeneracy weighting, whose
reciprocal pair structure mirrors the Einstein detailed balance $g_lB_{lu}=g_uB_{ul}$. -/
theorem degeneracy_theorem {kappa n avgCubed integratedAbs gl gu : ℝ} (hgl : gl ≠ 0)
    (hgu : gu ≠ 0) : DegeneracyStatement kappa n avgCubed integratedAbs gl gu :=
  sbRate_degeneracy_swap hgl hgu

/-- Card `TH-000100`, shape clause: only the normalized emission shape enters the spectral
average. -/
theorem shape_invariance_theorem {N : ℕ} (nu F : Fin N → ℝ) (c : ℝ) (hc : c ≠ 0) :
    ShapeInvarianceStatement nu F c :=
  avgInvCube_smul nu F c hc

/-- Card `TH-000100`, unit clause: the prefactor is tied to the wavenumber unit. -/
theorem wavenumber_convention_theorem {N : ℕ} (nu F : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    (kappa n gl gu b s : ℝ) (hs : s ≠ 0) :
    WavenumberConventionStatement nu F kappa n gl gu b s :=
  sbRate_wavenumber_rescale nu F hnu kappa n gl gu b s hs

/-- Card `TH-000100`, non-triviality witness. -/
theorem nontriviality_theorem : NontrivialityStatement :=
  nontriviality

end SB
