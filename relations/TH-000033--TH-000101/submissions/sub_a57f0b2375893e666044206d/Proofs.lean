/-
  ChemRelation — Proofs.lean
  Formal relation between:
    Left  : TH-000033 v3 — Kasha–Vavilov Rule (`KashaVavilov`)
    Right : TH-000101 v3 — Kramers–Kronig Causal Optical-Response Relations (`KKR`)

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.

  Contents:
  * ladder lemmas derived from the accepted TH-000033 interface
    (`icBranch_le_one`, `cascade_le_one`, `cascade_eq_one_iff_kasha`,
    `fluoYield_eq_radBranch_zero_iff`, `fluoYield_eq_iff_vavilov`);
  * the shared scalar identity `chi_re_zero_eq_radBranch` (right static
    dispersion = left radiative branching ratio);
  * the primary relation proof `result_core` (renamed `ChemRelation.Result` in
    `Statements.lean`), its Vavilov corollary, and the distinguishability lemma;
  * the refutation of the naive loss/absorption identification;
  * the concrete non-empty witnesses (`witness_kasha`, `witness_distinguishable`).

  No `sorry`, `admit`, custom `axiom`, `native_decide` or `unsafe` is used.
-/
import Definitions

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators

namespace ChemRelation

/-! ## Left-side ladder lemmas (derived; not part of TH-000033) -/

theorem icBranch_le_one {rad ic : ℕ → ℝ} {N n : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hn : n ≤ N) :
    KashaVavilov.icBranch rad ic n ≤ 1 := by
  rw [KashaVavilov.icBranch, div_le_one (h.decay_pos n hn)]
  simp only [KashaVavilov.decay]
  linarith [h.rad_nonneg n]

theorem cascade_le_one {rad ic : ℕ → ℝ} {N : ℕ} (h : KashaVavilov.RateData rad ic N) :
    KashaVavilov.cascade rad ic 0 N ≤ 1 := by
  induction N with
  | zero => rw [KashaVavilov.cascade_self]
  | succ N ih =>
      have hN : KashaVavilov.RateData rad ic N :=
        ⟨fun n hn => h.decay_pos n (Nat.le_succ_of_le hn), h.rad_nonneg, h.ic_nonneg⟩
      have hstep : KashaVavilov.cascade rad ic 0 (N + 1) =
          KashaVavilov.icBranch rad ic (N + 1) * KashaVavilov.cascade rad ic 0 N := by
        rw [KashaVavilov.cascade_succ (i := 0) (N := N) (Nat.zero_le N), mul_comm]
      rw [hstep]
      calc KashaVavilov.icBranch rad ic (N + 1) * KashaVavilov.cascade rad ic 0 N
          ≤ 1 * 1 := by
            refine mul_le_mul (icBranch_le_one h (le_refl (N + 1))) (ih hN) ?_ ?_
            · exact KashaVavilov.cascade_nonneg hN (Nat.zero_le N)
            · norm_num
        _ = 1 := by norm_num

theorem cascade_eq_one_iff_kasha {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) :
    KashaVavilov.cascade rad ic 0 N = 1 ↔ KashaVavilov.KashaRule rad ic N := by
  rw [KashaVavilov.kashaRule_iff_rad_zero h]
  induction N with
  | zero =>
      constructor
      · intro _ i hi _; omega
      · intro _; exact KashaVavilov.cascade_self rad ic 0
  | succ N ih =>
      have hN : KashaVavilov.RateData rad ic N :=
        ⟨fun n hn => h.decay_pos n (Nat.le_succ_of_le hn), h.rad_nonneg, h.ic_nonneg⟩
      have hstep : KashaVavilov.cascade rad ic 0 (N + 1) =
          KashaVavilov.icBranch rad ic (N + 1) * KashaVavilov.cascade rad ic 0 N := by
        rw [KashaVavilov.cascade_succ (i := 0) (N := N) (Nat.zero_le N), mul_comm]
      rw [hstep]
      constructor
      · intro hprod
        have hic_le : KashaVavilov.icBranch rad ic (N + 1) ≤ 1 := icBranch_le_one h (le_refl _)
        have hc_le : KashaVavilov.cascade rad ic 0 N ≤ 1 := cascade_le_one hN
        have hc_nn : 0 ≤ KashaVavilov.cascade rad ic 0 N :=
          KashaVavilov.cascade_nonneg hN (Nat.zero_le N)
        have hic_nn : 0 ≤ KashaVavilov.icBranch rad ic (N + 1) :=
          KashaVavilov.icBranch_nonneg h (le_refl _)
        have hmono : KashaVavilov.icBranch rad ic (N + 1) * KashaVavilov.cascade rad ic 0 N
            ≤ KashaVavilov.icBranch rad ic (N + 1) := by
          calc KashaVavilov.icBranch rad ic (N + 1) * KashaVavilov.cascade rad ic 0 N
              ≤ KashaVavilov.icBranch rad ic (N + 1) * 1 :=
                mul_le_mul_of_nonneg_left hc_le hic_nn
            _ = KashaVavilov.icBranch rad ic (N + 1) := mul_one _
        have hic_1 : KashaVavilov.icBranch rad ic (N + 1) = 1 := by nlinarith
        have hc_1 : KashaVavilov.cascade rad ic 0 N = 1 := by nlinarith
        have hdec : KashaVavilov.decay rad ic (N + 1) ≠ 0 :=
          ne_of_gt (h.decay_pos (N + 1) (le_refl _))
        have hrad : rad (N + 1) = 0 := by
          have h1 : KashaVavilov.decay rad ic (N + 1) = ic (N + 1) := by
            rw [KashaVavilov.icBranch] at hic_1
            exact ((div_eq_one_iff_eq hdec).mp hic_1).symm
          simp only [KashaVavilov.decay] at h1
          linarith
        intro i hi1 hiS
        rcases Nat.lt_or_eq_of_le hiS with hlt | heq
        · exact (ih hN).mp hc_1 i hi1 (Nat.le_of_lt_succ hlt)
        · rw [heq]; exact hrad
      · intro hrad0
        have hrad : rad (N + 1) = 0 := hrad0 (N + 1) (Nat.succ_pos N) (le_refl _)
        have hic_1 : KashaVavilov.icBranch rad ic (N + 1) = 1 := by
          rw [KashaVavilov.icBranch]
          have hd : KashaVavilov.decay rad ic (N + 1) = ic (N + 1) := by
            simp only [KashaVavilov.decay, hrad, zero_add]
          rw [hd]
          have hicne : ic (N + 1) ≠ 0 := by
            rw [← hd]
            exact ne_of_gt (h.decay_pos (N + 1) (le_refl _))
          exact div_self hicne
        have hc_1 : KashaVavilov.cascade rad ic 0 N = 1 :=
          (ih hN).mpr (fun j hj1 hjN => hrad0 j hj1 (le_trans hjN (Nat.le_succ N)))
        rw [hic_1, hc_1, one_mul]

theorem fluoYield_eq_radBranch_zero_of_kasha {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hK : KashaVavilov.KashaRule rad ic N) :
    KashaVavilov.fluoYield rad ic N = KashaVavilov.radBranch rad ic 0 := by
  have hloss := KashaVavilov.fluoYield_eq_one_sub_loss h
  have hc : KashaVavilov.cascade rad ic 0 N = 1 := (cascade_eq_one_iff_kasha h).mpr hK
  have hsum : KashaVavilov.radBranch rad ic 0 + KashaVavilov.icBranch rad ic 0 = 1 :=
    KashaVavilov.radBranch_add_icBranch (ne_of_gt (h.decay_pos 0 (Nat.zero_le N)))
  rw [hloss, hc, mul_one]
  linarith

theorem fluoYield_eq_radBranch_zero_iff {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hic : 0 < ic 0) :
    KashaVavilov.fluoYield rad ic N = KashaVavilov.radBranch rad ic 0 ↔
      KashaVavilov.KashaRule rad ic N := by
  constructor
  · intro heq
    have hloss := KashaVavilov.fluoYield_eq_one_sub_loss h
    have hsum : KashaVavilov.radBranch rad ic 0 + KashaVavilov.icBranch rad ic 0 = 1 :=
      KashaVavilov.radBranch_add_icBranch (ne_of_gt (h.decay_pos 0 (Nat.zero_le N)))
    have hicb_pos : 0 < KashaVavilov.icBranch rad ic 0 := by
      rw [KashaVavilov.icBranch]
      exact div_pos hic (h.decay_pos 0 (Nat.zero_le N))
    have hkey : KashaVavilov.icBranch rad ic 0 * KashaVavilov.cascade rad ic 0 N =
        KashaVavilov.icBranch rad ic 0 := by linarith
    have hkey' : KashaVavilov.icBranch rad ic 0 * KashaVavilov.cascade rad ic 0 N =
        KashaVavilov.icBranch rad ic 0 * 1 := by rw [hkey, mul_one]
    have hc : KashaVavilov.cascade rad ic 0 N = 1 :=
      mul_left_cancel₀ (ne_of_gt hicb_pos) hkey'
    exact (cascade_eq_one_iff_kasha h).mp hc
  · intro hK
    exact fluoYield_eq_radBranch_zero_of_kasha h hK

theorem fluoYield_eq_iff_vavilov {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hic : 0 < ic 0) :
    KashaVavilov.fluoYield rad ic N = KashaVavilov.radBranch rad ic 0 ↔
      KashaVavilov.VavilovUpTo rad ic N :=
  (fluoYield_eq_radBranch_zero_iff h hic).trans (KashaVavilov.kashaRule_iff_vavilovUpTo h hic)



/-- The left branching ratio is exactly the right static dispersion: for a ladder
satisfying `RateData`, the single-pole response with oscillator strength `rad 0`
and linewidth `decay rad ic 0` has `χ'(0) = radBranch rad ic 0`. This is the
shared scalar of the relation. -/
theorem chi_re_zero_eq_radBranch {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) :
    (lorentzSusceptibility (rad 0) (KashaVavilov.decay rad ic 0)
        (ne_of_gt (h.decay_pos 0 (Nat.zero_le N)))).chi_re 0 =
      KashaVavilov.radBranch rad ic 0 := by
  show lorentzRe (rad 0) (KashaVavilov.decay rad ic 0) 0 = KashaVavilov.radBranch rad ic 0
  rw [lorentzRe_zero (ne_of_gt (h.decay_pos 0 (Nat.zero_le N)))]
  rfl

/-- Under the bridge premise, the left card's Kasha rule, the left card's closed
Vavilov rule, and the right card's static-dispersion identity are the same
criterion, and the single-pole response carries the right card's even/odd sector
structure and upper-half-plane boundedness. -/
theorem result_core {rad ic : ℕ → ℝ} {N : ℕ} {A Γ : ℝ} {χ : KKR.Susceptibility}
    (hB : bridgePremise rad ic N A Γ χ) :
    (KashaVavilov.KashaRule rad ic N ↔ KashaVavilov.VavilovUpTo rad ic N) ∧
    (KashaVavilov.KashaRule rad ic N ↔
      KashaVavilov.fluoYield rad ic N = χ.chi_re 0) ∧
    (χ.chi_re 0 = 1 - (Γ - A) / Γ) ∧
    (KKR.EvenDispersion χ ∧ KKR.OddAbsorption χ) ∧
    KKR.BoundedUpperHalfPlane χ.chi := by
  have hΓne : Γ ≠ 0 := ne_of_gt hB.width_pos
  have hAnn : 0 ≤ A := by
    rw [hB.strength_eq]
    exact hB.rateData.rad_nonneg 0
  -- the shared scalar: right static dispersion = left radiative branching ratio
  have hchi : χ.chi_re 0 = KashaVavilov.radBranch rad ic 0 := by
    rw [congrFun hB.chi_re_eq 0, lorentzRe_zero hΓne]
    simp only [KashaVavilov.radBranch, KashaVavilov.decay, hB.strength_eq, hB.width_eq]
  have hAΓ : KashaVavilov.radBranch rad ic 0 = A / Γ := by
    simp only [KashaVavilov.radBranch, KashaVavilov.decay, hB.strength_eq, hB.width_eq]
  refine ⟨KashaVavilov.kashaRule_iff_vavilovUpTo hB.rateData hB.ic_pos, ?_, ?_, ?_, ?_⟩
  · rw [hchi]
    exact (fluoYield_eq_radBranch_zero_iff hB.rateData hB.ic_pos).symm
  · rw [hchi, hAΓ]
    have hl : A / Γ = 1 - (Γ - A) / Γ := by
      have h0 := lorentz_loss_complement (A := A) hΓne
      rwa [lorentzRe_zero hΓne] at h0
    exact hl
  · constructor
    · intro ω
      rw [congrFun hB.chi_re_eq (-ω), congrFun hB.chi_re_eq ω]
      simp only [lorentzRe]
      rw [show (-ω) ^ 2 = ω ^ 2 by ring]
    · intro ω
      rw [congrFun hB.chi_im_eq (-ω), congrFun hB.chi_im_eq ω]
      simp only [lorentzIm]
      rw [show (-ω) ^ 2 = ω ^ 2 by ring]
      ring
  · rw [hB.chi_eq]
    exact lorentz_bounded hAnn hB.width_pos

/-- Corollary: within the bridge, the left yield equals the right static
dispersion exactly when Vavilov's rule holds up to `N`. -/
theorem result_vavilov {rad ic : ℕ → ℝ} {N : ℕ} {A Γ : ℝ} {χ : KKR.Susceptibility}
    (hB : bridgePremise rad ic N A Γ χ) :
    KashaVavilov.fluoYield rad ic N = χ.chi_re 0 ↔ KashaVavilov.VavilovUpTo rad ic N := by
  have hchi : χ.chi_re 0 = KashaVavilov.radBranch rad ic 0 := by
    rw [congrFun hB.chi_re_eq 0, lorentzRe_zero (ne_of_gt hB.width_pos)]
    simp only [KashaVavilov.radBranch, KashaVavilov.decay, hB.strength_eq, hB.width_eq]
  rw [hchi]
  exact fluoYield_eq_iff_vavilov hB.rateData hB.ic_pos

/-- Distinguishability: inside the bridge, a strict failure of the Kasha rule
forces the left yield to differ from the right static dispersion. The two
theories are therefore not interchangeable outside the Kasha regime; they are
separated by a level-dependence measurement of the fluorescence yield. -/
theorem result_distinguishes {rad ic : ℕ → ℝ} {N : ℕ} {A Γ : ℝ} {χ : KKR.Susceptibility}
    (hB : bridgePremise rad ic N A Γ χ) (hK : ¬ KashaVavilov.KashaRule rad ic N) :
    KashaVavilov.fluoYield rad ic N ≠ χ.chi_re 0 := by
  have hchi : χ.chi_re 0 = KashaVavilov.radBranch rad ic 0 := by
    rw [congrFun hB.chi_re_eq 0, lorentzRe_zero (ne_of_gt hB.width_pos)]
    simp only [KashaVavilov.radBranch, KashaVavilov.decay, hB.strength_eq, hB.width_eq]
  intro heq
  exact hK ((fluoYield_eq_radBranch_zero_iff hB.rateData hB.ic_pos).mp (by rw [← hchi]; exact heq))

/-- Refutation of the naive loss/absorption identification: for a
conjugate-symmetric single-pole response the absorption at zero frequency always
vanishes (`χ''(0) = 0`), so the lowest-level loss channel `icBranch rad ic 0`,
which is strictly positive under the bridge, cannot be identified with `χ''(0)`.
The loss channel must instead be read as the width deficit `1 - χ'(0)`. -/
theorem exclusion_naive_loss_absorption {rad ic : ℕ → ℝ} {N : ℕ} {A Γ : ℝ}
    {χ : KKR.Susceptibility} (hB : bridgePremise rad ic N A Γ χ) :
    χ.chi_im 0 = 0 ∧
      (0 < ic 0 → KashaVavilov.icBranch rad ic 0 ≠ χ.chi_im 0) := by
  have him : χ.chi_im 0 = 0 := by
    rw [congrFun hB.chi_im_eq 0]
    exact lorentzIm_zero A Γ
  refine ⟨him, fun hic => ?_⟩
  rw [him]
  have hpos : 0 < KashaVavilov.icBranch rad ic 0 := by
    rw [KashaVavilov.icBranch]
    exact div_pos hic (hB.rateData.decay_pos 0 (Nat.zero_le N))
  linarith



/-! ## Concrete non-empty witnesses -/

/-- Non-emptiness of the bridge in the Kasha regime: a two-level ladder whose
upper level is purely nonradiative (`rad 1 = 0`, `ic ≡ 1`), with the single-pole
response of strength `1` and linewidth `2`. Kasha and Vavilov both hold, and the
left yield equals the right static dispersion `χ'(0) = 1/2`. -/
theorem witness_kasha :
    ∃ (rad ic : ℕ → ℝ) (A Γ : ℝ) (χ : KKR.Susceptibility),
      bridgePremise rad ic 1 A Γ χ ∧
      KashaVavilov.KashaRule rad ic 1 ∧
      KashaVavilov.VavilovUpTo rad ic 1 ∧
      KashaVavilov.fluoYield rad ic 1 = χ.chi_re 0 ∧
      χ.chi_re 0 = 1 / 2 := by
  have hR : KashaVavilov.RateData (fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
      (fun _ => 1) 1 := by
    refine ⟨fun n hn => ?_, fun n => ?_, fun _ => by norm_num⟩
    · interval_cases n <;> norm_num [KashaVavilov.decay]
    · split_ifs <;> norm_num
  have hK : KashaVavilov.KashaRule (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (fun _ => 1) 1 :=
    KashaVavilov.kashaRule_of_rad_zero hR (fun i hi1 hi2 => by
      have hi : i = 1 := by omega
      subst hi
      norm_num)
  have hV : KashaVavilov.VavilovUpTo (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (fun _ => 1) 1 :=
    (KashaVavilov.kashaRule_iff_vavilovUpTo hR (by norm_num)).mp hK
  have hF : KashaVavilov.fluoYield (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (fun _ => 1) 1
      = KashaVavilov.radBranch (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (fun _ => 1) 0 :=
    fluoYield_eq_radBranch_zero_of_kasha hR hK
  have hhalf : KashaVavilov.radBranch (fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
      (fun _ => 1) 0 = 1 / 2 := by
    norm_num [KashaVavilov.radBranch, KashaVavilov.decay]
  refine ⟨fun n : ℕ => if n = 0 then (1 : ℝ) else 0, fun _ => 1, 1, 1 + 1,
    lorentzSusceptibility 1 (1 + 1) (by norm_num), ?_, hK, hV, ?_, ?_⟩
  · refine ⟨hR, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num [KashaVavilov.decay], rfl, rfl, rfl⟩
  · rw [hF, hhalf]
    show (1 : ℝ) / 2 = lorentzRe 1 (1 + 1) 0
    rw [lorentzRe_zero (by norm_num)]
    norm_num
  · show lorentzRe 1 (1 + 1) 0 = 1 / 2
    rw [lorentzRe_zero (by norm_num)]
    norm_num

/-- Witness of distinguishability: the uniform ladder (`rad ≡ 1`, `ic ≡ 1`) also
satisfies the bridge premise, but its upper level radiates, so Kasha fails and
the left yield is `3/4` while the right static dispersion stays at `1/2`. The
bridge alone therefore does not force the equality: the equality criterion is
exactly the Kasha rule. -/
theorem witness_distinguishable :
    ∃ (rad ic : ℕ → ℝ) (A Γ : ℝ) (χ : KKR.Susceptibility),
      bridgePremise rad ic 1 A Γ χ ∧
      ¬ KashaVavilov.KashaRule rad ic 1 ∧
      KashaVavilov.fluoYield rad ic 1 = 3 / 4 ∧
      χ.chi_re 0 = 1 / 2 ∧
      KashaVavilov.fluoYield rad ic 1 ≠ χ.chi_re 0 := by
  have hR : KashaVavilov.RateData (fun _ : ℕ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 := by
    refine ⟨fun n hn => ?_, fun _ => by norm_num, fun _ => by norm_num⟩
    interval_cases n <;> norm_num [KashaVavilov.decay]
  have hF : KashaVavilov.fluoYield (fun _ : ℕ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 = 3 / 4 := by
    norm_num [KashaVavilov.fluoYield, KashaVavilov.emitYield, KashaVavilov.cascade,
      KashaVavilov.radBranch, KashaVavilov.icBranch, KashaVavilov.decay,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_Icc_succ_top,
      Finset.sum_singleton, Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
  have hK : ¬ KashaVavilov.KashaRule (fun _ : ℕ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 :=
    KashaVavilov.not_kashaRule_of_rad_pos (i := 1) hR (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun _ => 1, fun _ => 1, 1, 1 + 1, lorentzSusceptibility 1 (1 + 1) (by norm_num),
    ?_, hK, hF, ?_, ?_⟩
  · refine ⟨hR, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num [KashaVavilov.decay], rfl, rfl, rfl⟩
  · show lorentzRe 1 (1 + 1) 0 = 1 / 2
    rw [lorentzRe_zero (by norm_num)]
    norm_num
  · rw [hF]
    show (3 : ℝ) / 4 ≠ lorentzRe 1 (1 + 1) 0
    rw [lorentzRe_zero (by norm_num)]
    norm_num


end ChemRelation
