/-
  ChemLean — Zero-Differential-Overlap semiempirical methods (TH-000083),
  card-facing statements.

  The card's statement is formalized as statements about the two-electron
  integral table `I` and the AO-to-atom assignment `atom`:

  * `zdo_reduces_to_coulomb` — the full-ZDO approximation keeps only
    Coulomb-type integrals `(μμ|λλ)`, so the surviving two-electron
    integrals are Coulomb-type terms;
  * `nddo_support_at_most_two_centers` — every nonzero NDDO integral lies
    on at most two atoms;
  * `nddo_retains_one_center` — all one-center integrals are retained by
    NDDO;
  * `nddo_retains_two_center_coulomb` — all two-center Coulomb integrals
    `(μμ|λλ)` are retained by NDDO;
  * `nddo_neglects_multi_center` — every three-center or four-center
    integral is set to zero by NDDO;
  * `nddo_retains_zdo` — NDDO retains every integral retained by full ZDO
    (NDDO is the milder approximation);
  * `zdo_neglects_of_nddo_neglects` — every integral neglected by NDDO is
    also neglected by full ZDO;
  * `cndo_applies_zdo_throughout` — CNDO is the full-ZDO truncation;
  * `indo_retains_selected_exchange` and
    `indo_retains_one_center_exchange` — INDO retains selected one-center
    exchange integrals `(μν|μν)`;
  * `indo_eq_cndo_outside_exchange` — away from selected exchange
    positions, INDO agrees with CNDO;
  * `indo_retains_exchange_where_cndo_neglects` — at a selected exchange
    position, INDO retains the integral while CNDO drops it;
  * `mndo_am1_pm3_use_nddo` — MNDO, AM1 and PM3 all use NDDO;
  * `method_uses_nddo_truncation` — the truncation of every named method
    is the NDDO truncation;
  * `zdo_nddo_classification` — the combined characterization of the
    ZDO/NDDO hierarchy (the primary declaration).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemLean.ZDO

variable {AO Atom : Type*}

/-- Full ZDO reduces every surviving two-electron integral to a
Coulomb-type term `(μμ|λλ)`: a nonzero ZDO integral satisfies `μ = ν` and
`κ = σ`. -/
theorem zdo_reduces_to_coulomb [DecidableEq AO] (I : IntegralTable AO)
    {μ ν κ σ : AO} (h : zdo I μ ν κ σ ≠ 0) : CoulombType μ ν κ σ :=
  zdo_of_ne I h

/-- Every nonzero NDDO integral lies on at most two atoms: the pair `(μ,ν)`
is on one atom and the pair `(κ,σ)` is on one atom. -/
theorem nddo_support_at_most_two_centers [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO} (h : nddo atom I μ ν κ σ ≠ 0) :
    AtMostTwoCenters atom μ ν κ σ :=
  nddo_of_ne atom I h

/-- NDDO retains all one-center integrals (all four AO indices on one
atom). -/
theorem nddo_retains_one_center [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO} (h : OneCenter atom μ ν κ σ) :
    nddo atom I μ ν κ σ = I μ ν κ σ :=
  nddo_keep_of_one_center atom I h

/-- NDDO retains all two-center Coulomb integrals `(μμ|κκ)` whose two
charge distributions sit on different atoms. -/
theorem nddo_retains_two_center_coulomb [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO} (hμν : μ = ν) (hκσ : κ = σ)
    (hAB : atom μ ≠ atom κ) : nddo atom I μ ν κ σ = I μ ν κ σ :=
  nddo_keep_of_two_center_coulomb atom I hμν hκσ hAB

/-- NDDO neglects every integral that is not on at most two atoms; this is
exactly the class of three-center and four-center integrals. -/
theorem nddo_neglects_multi_center [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO}
    (h : ¬ AtMostTwoCenters atom μ ν κ σ) : nddo atom I μ ν κ σ = 0 :=
  nddo_drop_of_not_at_most_two atom I h

/-- NDDO retains every integral retained by full ZDO: the NDDO
approximation is milder than full ZDO. -/
theorem nddo_retains_zdo [DecidableEq AO] [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO} (h : zdo I μ ν κ σ ≠ 0) :
    nddo atom I μ ν κ σ = I μ ν κ σ :=
  nddo_keep_of_zdo_ne atom I h

/-- Every integral neglected by NDDO is also neglected by full ZDO. -/
theorem zdo_neglects_of_nddo_neglects [DecidableEq AO] [DecidableEq Atom]
    (atom : AO → Atom) (I : IntegralTable AO) {μ ν κ σ : AO}
    (h : nddo atom I μ ν κ σ = 0) : zdo I μ ν κ σ = 0 :=
  zdo_drop_of_nddo_drop atom I h

/-- Applying the NDDO truncation to an already ZDO-truncated table leaves it
unchanged: NDDO is coarser than full ZDO, so it never removes an integral
that ZDO already retained. -/
theorem nddo_after_zdo [DecidableEq AO] [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) : nddo atom (zdo I) = zdo I := by
  funext μ ν κ σ
  unfold nddo
  by_cases hz : zdo I μ ν κ σ = 0
  · by_cases hkeep : (fun a b : AO => atom a = atom b) μ ν ∧
        (fun a b : AO => atom a = atom b) κ σ
    · exact truncate_keep (zdo I) hkeep.1 hkeep.2
    · rw [truncate_drop (zdo I) hkeep, hz]
  · have hc := zdo_of_ne I hz
    have hkeep : (fun a b : AO => atom a = atom b) μ ν ∧
        (fun a b : AO => atom a = atom b) κ σ := by
      constructor
      · rw [hc.1]
      · rw [hc.2]
    exact truncate_keep (zdo I) hkeep.1 hkeep.2

/-- Truncating the NDDO table by full ZDO gives the ZDO table itself: ZDO
only reads the Coulomb-type entries, which NDDO always retains. -/
theorem zdo_after_nddo [DecidableEq AO] [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) : zdo (nddo atom I) = zdo I := by
  funext μ ν κ σ
  by_cases h : μ = ν ∧ κ = σ
  · have hnd : nddo atom I μ ν κ σ = I μ ν κ σ := by
      unfold nddo
      exact truncate_keep I (show atom μ = atom ν by rw [h.1])
        (show atom κ = atom σ by rw [h.2])
    unfold zdo
    rw [truncate_keep (nddo atom I) h.1 h.2, truncate_keep I h.1 h.2]
    exact hnd
  · unfold zdo
    rw [truncate_drop (nddo atom I) h, truncate_drop I h]

/-- CNDO applies ZDO throughout: its integral table is the full-ZDO
truncation. -/
theorem cndo_applies_zdo_throughout [DecidableEq AO] (I : IntegralTable AO) :
    cndo I = zdo I := rfl

/-- INDO retains the selected one-center exchange integral `(μν|μν)`. -/
theorem indo_retains_selected_exchange [DecidableEq AO] (X : AO → AO → Prop)
    [DecidableRel X] (I : IntegralTable AO) {μ ν : AO} (hX : X μ ν)
    (hne : μ ≠ ν) : indo X I μ ν μ ν = I μ ν μ ν :=
  indo_keep X I hX hne

/-- If the INDO selection consists of one-center exchange pairs, then every
retained selected exchange integral is a one-center integral. -/
theorem indo_retains_one_center_exchange [DecidableEq AO] [DecidableEq Atom]
    (atom : AO → Atom) (X : AO → AO → Prop) [DecidableRel X]
    (I : IntegralTable AO) (hX : OneCenterExchangeSelection atom X)
    {μ ν : AO} (hsel : X μ ν) : indo X I μ ν μ ν = I μ ν μ ν :=
  indo_keep X I hsel (hX μ ν hsel).2

/-- Away from selected exchange positions, INDO agrees with CNDO. -/
theorem indo_eq_cndo_outside_exchange [DecidableEq AO] (X : AO → AO → Prop)
    [DecidableRel X] (I : IntegralTable AO) (μ ν κ σ : AO)
    (h : ¬ IsExchangePosition X μ ν κ σ) :
    indo X I μ ν κ σ = cndo I μ ν κ σ :=
  indo_cndo_eq X I μ ν κ σ h

/-- At a selected exchange position, INDO retains the integral while CNDO
sets it to zero: INDO genuinely differs from CNDO by the selected one-center
exchange integrals. -/
theorem indo_retains_exchange_where_cndo_neglects [DecidableEq AO]
    (X : AO → AO → Prop) [DecidableRel X] (I : IntegralTable AO) {μ ν : AO}
    (hX : X μ ν) (hne : μ ≠ ν) :
    indo X I μ ν μ ν = I μ ν μ ν ∧ cndo I μ ν μ ν = 0 := by
  constructor
  · exact indo_keep X I hX hne
  · unfold cndo zdo
    exact truncate_drop I (fun hc => hne hc.1)

/-- MNDO, AM1 and PM3 all use the NDDO integral-neglect scheme. -/
theorem mndo_am1_pm3_use_nddo :
    mndo.scheme = Scheme.NDDO ∧ am1.scheme = Scheme.NDDO ∧
      pm3.scheme = Scheme.NDDO :=
  ⟨rfl, rfl, rfl⟩

/-- The integral truncation used by every named semiempirical method is the
NDDO truncation. -/
theorem method_uses_nddo_truncation [DecidableEq AO] [DecidableEq Atom]
    (m : SemiempiricalMethod) (atom : AO → Atom) (X : AO → AO → Prop)
    [DecidableRel X] : Scheme.truncate atom X m.scheme = nddo atom := by
  cases m <;> rfl

/-- **Combined ZDO/NDDO classification.**  For every two-electron integral
table `I` and every AO-to-atom assignment `atom`:

  (i) full ZDO keeps only Coulomb-type integrals;
  (ii) every nonzero NDDO integral lies on at most two atoms;
  (iii) NDDO retains every one-center integral;
  (iv) NDDO retains every two-center Coulomb integral;
  (v) NDDO neglects every three-center or four-center integral;
  (vi) NDDO retains every integral retained by full ZDO.

  This is the card's integral-neglect content: full ZDO sets the differential
  overlaps `φ_μ φ_ν` with `μ ≠ ν` to zero, reducing the two-electron
  integrals to Coulomb-type terms, while NDDO only does so for AO pairs on
  different atoms and hence retains all one-center and two-center Coulomb
  integrals but neglects all three-center and four-center integrals. -/
theorem zdo_nddo_classification [DecidableEq AO] [DecidableEq Atom]
    (atom : AO → Atom) (I : IntegralTable AO) :
    (∀ μ ν κ σ : AO, zdo I μ ν κ σ ≠ 0 → CoulombType μ ν κ σ) ∧
      (∀ μ ν κ σ : AO, nddo atom I μ ν κ σ ≠ 0 →
        AtMostTwoCenters atom μ ν κ σ) ∧
      (∀ μ ν κ σ : AO, OneCenter atom μ ν κ σ →
        nddo atom I μ ν κ σ = I μ ν κ σ) ∧
      (∀ μ ν κ σ : AO, TwoCenterCoulomb atom μ ν κ σ →
        nddo atom I μ ν κ σ = I μ ν κ σ) ∧
      (∀ μ ν κ σ : AO, ¬ AtMostTwoCenters atom μ ν κ σ →
        nddo atom I μ ν κ σ = 0) ∧
      (∀ μ ν κ σ : AO, zdo I μ ν κ σ ≠ 0 →
        nddo atom I μ ν κ σ = I μ ν κ σ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν κ σ h
    exact zdo_reduces_to_coulomb I h
  · intro μ ν κ σ h
    exact nddo_support_at_most_two_centers atom I h
  · intro μ ν κ σ h
    exact nddo_retains_one_center atom I h
  · intro μ ν κ σ h
    exact nddo_retains_two_center_coulomb atom I h.1 h.2.1 h.2.2
  · intro μ ν κ σ h
    exact nddo_neglects_multi_center atom I h
  · intro μ ν κ σ h
    exact nddo_retains_zdo atom I h

end ChemLean.ZDO
