/-
  ChemLean — Zero-Differential-Overlap semiempirical methods (TH-000083),
  technical lemmas.

  This module proves the elementary facts about the generic truncation
  `truncate` and instantiates them for the ZDO, NDDO and INDO tables.  The
  card-facing statements are in `Statements.lean`.

  Main technical results:

  * `truncate_keep`, `truncate_drop` — the two evaluation rules of the
    generic truncation;
  * `zdo_iff`, `nddo_iff` — exact characterizations of the retained
    integrals (retention iff the relevant AO pairs are kept and the parent
    integral is nonzero);
  * `nddo_keep_of_one_center`, `nddo_keep_of_two_center_coulomb`,
    `nddo_drop_of_not_at_most_two`, `nddo_keep_of_zdo_ne`,
    `zdo_drop_of_nddo_drop` — the ZDO/NDDO hierarchy;
  * `indo_keep`, `indo_cndo_eq` — retention of selected exchange integrals
    and agreement of INDO with CNDO away from selected exchange positions.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

namespace ChemLean.ZDO

variable {AO Atom : Type*}

/-- Evaluation rule: the generic truncation keeps the parent integral when
both AO pairs are retained by `keep`. -/
theorem truncate_keep {keep : AO → AO → Prop} [DecidableRel keep]
    (I : IntegralTable AO) {μ ν κ σ : AO} (hμν : keep μ ν) (hκσ : keep κ σ) :
    truncate keep I μ ν κ σ = I μ ν κ σ := by
  unfold truncate
  rw [if_pos ⟨hμν, hκσ⟩]

/-- Evaluation rule: the generic truncation replaces the integral by zero
when at least one AO pair is not retained by `keep`. -/
theorem truncate_drop {keep : AO → AO → Prop} [DecidableRel keep]
    (I : IntegralTable AO) {μ ν κ σ : AO} (h : ¬ (keep μ ν ∧ keep κ σ)) :
    truncate keep I μ ν κ σ = 0 := by
  unfold truncate
  rw [if_neg h]

/-- Exact characterization of the full-ZDO table: an integral survives if
and only if it is Coulomb-type and the parent integral is nonzero. -/
theorem zdo_iff [DecidableEq AO] (I : IntegralTable AO) (μ ν κ σ : AO) :
    zdo I μ ν κ σ ≠ 0 ↔ CoulombType μ ν κ σ ∧ I μ ν κ σ ≠ 0 := by
  by_cases h : μ = ν ∧ κ = σ
  · have hc : CoulombType μ ν κ σ := h
    unfold zdo
    rw [truncate_keep I h.1 h.2]
    constructor
    · intro hI
      exact ⟨hc, hI⟩
    · intro hI
      exact hI.2
  · have hc : ¬ CoulombType μ ν κ σ := h
    unfold zdo
    rw [truncate_drop I h]
    constructor
    · intro h0
      exact absurd rfl h0
    · intro hI
      exact absurd hI.1 hc

/-- Exact characterization of the NDDO table: an integral survives if and
only if both AO pairs lie on one atom and the parent integral is nonzero. -/
theorem nddo_iff [DecidableEq Atom] (atom : AO → Atom) (I : IntegralTable AO)
    (μ ν κ σ : AO) :
    nddo atom I μ ν κ σ ≠ 0 ↔ AtMostTwoCenters atom μ ν κ σ ∧ I μ ν κ σ ≠ 0 := by
  by_cases h : atom μ = atom ν ∧ atom κ = atom σ
  · have hc : AtMostTwoCenters atom μ ν κ σ := h
    unfold nddo
    rw [truncate_keep I h.1 h.2]
    constructor
    · intro hI
      exact ⟨hc, hI⟩
    · intro hI
      exact hI.2
  · have hc : ¬ AtMostTwoCenters atom μ ν κ σ := h
    unfold nddo
    rw [truncate_drop I h]
    constructor
    · intro h0
      exact absurd rfl h0
    · intro hI
      exact absurd hI.1 hc

/-- A nonzero full-ZDO integral is Coulomb-type. -/
theorem zdo_of_ne [DecidableEq AO] (I : IntegralTable AO) {μ ν κ σ : AO}
    (h : zdo I μ ν κ σ ≠ 0) : CoulombType μ ν κ σ :=
  ((zdo_iff I μ ν κ σ).mp h).1

/-- A nonzero NDDO integral lies on at most two atoms. -/
theorem nddo_of_ne [DecidableEq Atom] (atom : AO → Atom) (I : IntegralTable AO)
    {μ ν κ σ : AO} (h : nddo atom I μ ν κ σ ≠ 0) :
    AtMostTwoCenters atom μ ν κ σ :=
  ((nddo_iff atom I μ ν κ σ).mp h).1

/-- NDDO retains every one-center integral. -/
theorem nddo_keep_of_one_center [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO} (h : OneCenter atom μ ν κ σ) :
    nddo atom I μ ν κ σ = I μ ν κ σ := by
  unfold nddo
  exact truncate_keep I h.1 h.2.1

/-- NDDO retains every two-center Coulomb integral `(μμ|λλ)`. -/
theorem nddo_keep_of_two_center_coulomb [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO} (hμν : μ = ν) (hκσ : κ = σ)
    (_hAB : atom μ ≠ atom κ) : nddo atom I μ ν κ σ = I μ ν κ σ := by
  cases hμν
  cases hκσ
  unfold nddo
  exact truncate_keep I rfl rfl

/-- NDDO neglects every integral that is not on at most two atoms; this
covers all three-center and four-center integrals. -/
theorem nddo_drop_of_not_at_most_two [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) {μ ν κ σ : AO}
    (h : ¬ AtMostTwoCenters atom μ ν κ σ) : nddo atom I μ ν κ σ = 0 := by
  unfold nddo
  exact truncate_drop I h

/-- NDDO retains every integral retained by full ZDO: the NDDO approximation
is milder than the full ZDO approximation. -/
theorem nddo_keep_of_zdo_ne [DecidableEq AO] [DecidableEq Atom]
    (atom : AO → Atom) (I : IntegralTable AO) {μ ν κ σ : AO}
    (h : zdo I μ ν κ σ ≠ 0) : nddo atom I μ ν κ σ = I μ ν κ σ := by
  have hc := zdo_of_ne I h
  cases hc.1
  cases hc.2
  unfold nddo
  exact truncate_keep I rfl rfl

/-- Every integral neglected by NDDO is also neglected by full ZDO. -/
theorem zdo_drop_of_nddo_drop [DecidableEq AO] [DecidableEq Atom]
    (atom : AO → Atom) (I : IntegralTable AO) {μ ν κ σ : AO}
    (h : nddo atom I μ ν κ σ = 0) : zdo I μ ν κ σ = 0 := by
  by_contra hz
  have hret := nddo_keep_of_zdo_ne atom I hz
  have hzi : zdo I μ ν κ σ = I μ ν κ σ := by
    have hc := zdo_of_ne I hz
    unfold zdo
    exact truncate_keep I hc.1 hc.2
  rw [hret] at h
  exact hz (hzi.trans h)

/-- INDO retains the selected one-center exchange integral `(μν|μν)`. -/
theorem indo_keep [DecidableEq AO] (X : AO → AO → Prop) [DecidableRel X]
    (I : IntegralTable AO) {μ ν : AO} (hX : X μ ν) (hne : μ ≠ ν) :
    indo X I μ ν μ ν = I μ ν μ ν := by
  unfold indo
  have hnot : ¬ (μ = ν ∧ μ = ν) := fun h => hne h.1
  rw [if_neg hnot]
  rw [if_pos (show X μ ν ∧ μ = μ ∧ ν = ν from ⟨hX, rfl, rfl⟩)]

/-- Away from selected exchange positions, INDO agrees with CNDO. -/
theorem indo_cndo_eq [DecidableEq AO] (X : AO → AO → Prop) [DecidableRel X]
    (I : IntegralTable AO) (μ ν κ σ : AO)
    (h : ¬ IsExchangePosition X μ ν κ σ) :
    indo X I μ ν κ σ = cndo I μ ν κ σ := by
  by_cases hc : μ = ν ∧ κ = σ
  · unfold indo cndo zdo
    rw [if_pos hc, truncate_keep I hc.1 hc.2]
  · unfold indo cndo zdo
    rw [if_neg hc, if_neg (show ¬ (X μ ν ∧ κ = μ ∧ σ = ν) from h), truncate_drop I hc]

end ChemLean.ZDO
