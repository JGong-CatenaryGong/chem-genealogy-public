import Proofs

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
