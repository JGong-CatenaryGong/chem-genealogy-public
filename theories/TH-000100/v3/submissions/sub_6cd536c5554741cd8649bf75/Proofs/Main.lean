import Proofs.Basic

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
