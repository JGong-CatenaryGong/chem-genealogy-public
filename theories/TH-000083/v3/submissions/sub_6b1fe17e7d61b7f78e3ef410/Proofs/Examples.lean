/-
  ChemLean — Zero-Differential-Overlap semiempirical methods (TH-000083),
  concrete nontriviality checks.

  The AO index type is `ℕ` with the atom assignment `atom n = n / 2`
  (AOs 0,1 on atom 0; 2,3 on atom 1; 4,5 on atom 2; 6,7 on atom 3) and the
  unit integral table `unitTable ≡ 1`.  The checks instantiate the
  card-facing theorems and evaluate both sides numerically:

  * `zdo_keeps_coulomb`, `zdo_drops_overlap` — ZDO keeps `(00|22)` and
    drops the exchange integral `(01|01)`;
  * `nddo_keeps_one_center` — NDDO keeps the one-center exchange integral
    `(01|01)`;
  * `nddo_keeps_two_center_coulomb` — NDDO keeps `(00|22)`;
  * `nddo_drops_three_center`, `nddo_drops_four_center` — NDDO drops
    three- and four-center integrals;
  * `zdo_drops_where_nddo_keeps` — the NDDO approximation is strictly
    milder than full ZDO on this witness;
  * `indo_keeps_selected_exchange`, `cndo_drops_selected_exchange`,
    `indo_keeps_where_cndo_drops` — INDO retains the selected exchange
    integral that CNDO drops;
  * `indo_drops_non_selected`, `indo_cndo_agree_outside` — outside the
    selection INDO matches CNDO;
  * `mndo_truncation_is_nddo` — the MNDO truncation computes to NDDO.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements

namespace ChemLean.ZDO.Examples

/-- Concrete AO-to-atom assignment: AOs `2k` and `2k+1` sit on atom `k`. -/
def atom : ℕ → ℕ := fun n => n / 2

/-- The unit integral table used for the witness checks. -/
def unitTable : IntegralTable ℕ := fun _ _ _ _ => 1

/-- A concrete INDO exchange selection: the AO pair `(0,1)` (one-center,
distinct AOs). -/
def exchangeSel : ℕ → ℕ → Prop := fun μ ν => μ = 0 ∧ ν = 1

instance : DecidableRel exchangeSel := fun μ ν => by
  unfold exchangeSel
  infer_instance

/-- ZDO keeps the Coulomb integral `(00|22)`. -/
theorem zdo_keeps_coulomb : zdo unitTable 0 0 2 2 = 1 :=
  truncate_keep unitTable rfl rfl

/-- ZDO drops the exchange integral `(01|01)` because `0 ≠ 1`. -/
theorem zdo_drops_overlap : zdo unitTable 0 1 0 1 = 0 :=
  truncate_drop unitTable (by decide)

/-- NDDO keeps the one-center exchange integral `(01|01)`: AOs 0 and 1 are
on the same atom. -/
theorem nddo_keeps_one_center : nddo atom unitTable 0 1 0 1 = 1 :=
  nddo_retains_one_center atom unitTable (by decide)

/-- NDDO keeps the two-center Coulomb integral `(00|22)`: the two charge
distributions sit on atoms 0 and 1. -/
theorem nddo_keeps_two_center_coulomb : nddo atom unitTable 0 0 2 2 = 1 :=
  nddo_retains_two_center_coulomb atom unitTable rfl rfl (by decide)

/-- NDDO drops the three-center integral `(01|24)`: AOs 0,1 are on atom 0,
AO 2 on atom 1 and AO 4 on atom 2. -/
theorem nddo_drops_three_center : nddo atom unitTable 0 1 2 4 = 0 :=
  nddo_neglects_multi_center atom unitTable (by decide)

/-- NDDO drops the four-center integral `(02|46)`: the four AOs lie on four
different atoms. -/
theorem nddo_drops_four_center : nddo atom unitTable 0 2 4 6 = 0 :=
  nddo_neglects_multi_center atom unitTable (by decide)

/-- The hierarchy is strict on this witness: full ZDO drops the one-center
exchange integral `(01|01)`, while NDDO retains it. -/
theorem zdo_drops_where_nddo_keeps :
    zdo unitTable 0 1 0 1 = 0 ∧ nddo atom unitTable 0 1 0 1 = 1 :=
  ⟨zdo_drops_overlap, nddo_keeps_one_center⟩

/-- INDO retains the selected exchange integral `(01|01)`. -/
theorem indo_keeps_selected_exchange :
    indo exchangeSel unitTable 0 1 0 1 = 1 :=
  indo_retains_selected_exchange exchangeSel unitTable (by decide) (by decide)

/-- CNDO drops the same exchange integral `(01|01)`. -/
theorem cndo_drops_selected_exchange :
    cndo unitTable 0 1 0 1 = 0 := by
  unfold cndo zdo
  exact truncate_drop unitTable (by decide)

/-- INDO and CNDO genuinely differ on the selected exchange integral. -/
theorem indo_keeps_where_cndo_drops :
    indo exchangeSel unitTable 0 1 0 1 = 1 ∧ cndo unitTable 0 1 0 1 = 0 :=
  ⟨indo_keeps_selected_exchange, cndo_drops_selected_exchange⟩

/-- INDO drops an integral outside the exchange selection and outside the
Coulomb class: `(01|22)` is neither Coulomb-type nor selected. -/
theorem indo_drops_non_selected :
    indo exchangeSel unitTable 0 1 2 2 = 0 := by
  unfold indo
  rw [if_neg (by decide), if_neg (by decide)]

/-- Outside the exchange selection INDO and CNDO agree on `(01|22)`. -/
theorem indo_cndo_agree_outside :
    indo exchangeSel unitTable 0 1 2 2 = cndo unitTable 0 1 2 2 := by
  apply indo_eq_cndo_outside_exchange
  intro h
  exact absurd h.2.1 (by decide)

/-- The MNDO truncation is the NDDO truncation, by the general method
theorem. -/
theorem mndo_truncation_is_nddo :
    Scheme.truncate atom exchangeSel SemiempiricalMethod.MNDO.scheme =
      nddo atom :=
  method_uses_nddo_truncation SemiempiricalMethod.MNDO atom exchangeSel

end ChemLean.ZDO.Examples
