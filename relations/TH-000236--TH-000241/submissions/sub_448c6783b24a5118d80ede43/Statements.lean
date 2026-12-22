/-
  Relation TH-000236 (NCVR) <-> TH-000241 (HTVIB)

  Statements module: the main relation declaration `ChemRelation.Result`
  (`conditionalComposition`), the compatibility boundary / exclusion-point
  lemma, and the non-empty concrete witnesses.
-/
import Proofs

namespace ChemRelation

open NCVR HTVIB MeasureTheory
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Main relation result: conditional two-channel composition of
TH-000236 (NCVR) and TH-000241 (HTVIB).**

Candidate space: one species / excited state carrying both decay channels,
with one shared electronic model `M` (fixed `C > 0`, Condon-dark `μ₀ = 0`,
nonzero Herzberg–Teller vector `b ≠ 0`) and one shared nonradiative parameter
pair `(γ > 0, V ≠ 0)`, compared across a solvent environment `Γsol` and an
aggregated environment `Γagg`, both with zero mean nuclear coordinate.  The
radiative input of the left yield formula `NCVR.quantumYield` is aligned with
the right ensemble-mean radiative rate `meanRadiativeRate M Γ` through the
explicit bridge premise `hbp : bridgePremise M Γsol Γagg kr_sol kr_agg`.

Hypotheses (all explicit):
* `hmu : M.mu0 = 0`, `hb : M.b ≠ 0` — Condon-dark HT activation (right);
* `hγ : 0 < γ`, `hV : V ≠ 0` — golden-rule prefactor and coupling (left);
* `hmean_sol`, `hmean_agg` — zero-mean environments (right);
* `hvar : Γsol.variance < Γagg.variance` — aggregation increases the nuclear
  coordinate variance (the direction is not asserted by either artifact);
* `0 ≤ Wagg < Wsol` — aggregation decreases the Franck–Condon-weighted
  density (the microscopic aggregation model is not derived by either side);
* `hbp` — BP1 alignment of `kr_sol`, `kr_agg` with the ensemble mean rates.

Conclusions:
1. pointwise template identity: `M.radiativeRate Q = NCVR.nonradiativeRate M.C ‖M.b‖ (Q²)`;
2. pointwise positivity of the Condon-dark HT rate via `NCVR.nonradiativeRate_positive`;
3–4. ensemble-mean template identities at `W := Γ.variance`;
5. `0 ≤ kr_sol < kr_agg` (strict ordering of the aligned radiative inputs);
6. left aggregation inequality for the nonradiative channel (positivity at
   `Wsol > 0` and `k_nr,agg < k_nr,sol`);
7. composed two-channel quantum yield strictly increases:
   `composedYield kr_sol γ V Wsol < composedYield kr_agg γ V Wagg`;
8. the same strict increase written directly with the ensemble-mean
   radiative rates, with no auxiliary `kr` variables. -/
theorem Result
    (M : HTVIB.Model E) (γ V kr_sol kr_agg : ℝ)
    (Γsol Γagg : HTVIB.Environment)
    (hmu : M.mu0 = 0) (hb : M.b ≠ 0)
    (hγ : 0 < γ) (hV : V ≠ 0)
    (hmean_sol : Γsol.mean = 0) (hmean_agg : Γagg.mean = 0)
    (hvar : Γsol.variance < Γagg.variance)
    (Wagg Wsol : ℝ) (hWagg : 0 ≤ Wagg) (hWlt : Wagg < Wsol)
    (hbp : bridgePremise M Γsol Γagg kr_sol kr_agg) :
    (∀ Q : ℝ, M.radiativeRate Q = NCVR.nonradiativeRate M.C ‖M.b‖ (Q ^ 2)) ∧
    (∀ Q : ℝ, Q ≠ 0 → 0 < M.radiativeRate Q) ∧
    (meanRadiativeRate M Γsol = NCVR.nonradiativeRate M.C ‖M.b‖ Γsol.variance) ∧
    (meanRadiativeRate M Γagg = NCVR.nonradiativeRate M.C ‖M.b‖ Γagg.variance) ∧
    (0 ≤ kr_sol ∧ kr_sol < kr_agg) ∧
    (0 < NCVR.nonradiativeRate γ V Wsol ∧
      NCVR.nonradiativeRate γ V Wagg < NCVR.nonradiativeRate γ V Wsol) ∧
    (composedYield kr_sol γ V Wsol < composedYield kr_agg γ V Wagg) ∧
    (NCVR.quantumYield (meanRadiativeRate M Γsol) (NCVR.nonradiativeRate γ V Wsol) <
      NCVR.quantumYield (meanRadiativeRate M Γagg) (NCVR.nonradiativeRate γ V Wagg)) := by
  obtain ⟨hkr_sol, hkr_agg⟩ := hbp
  have hWsol : 0 < Wsol := lt_of_le_of_lt hWagg hWlt
  have hknr_pos : 0 < NCVR.nonradiativeRate γ V Wsol :=
    NCVR.nonradiativeRate_positive hγ hV hWsol
  have hknr_lt : NCVR.nonradiativeRate γ V Wagg < NCVR.nonradiativeRate γ V Wsol :=
    NCVR.nonradiativeRate_aggregation_lt hγ hV hWagg hWlt
  have hknr_nonneg : 0 ≤ NCVR.nonradiativeRate γ V Wagg :=
    NCVR.nonradiativeRate_nonnegative_aux (le_of_lt hγ) hWagg
  have hkr_nonneg : 0 ≤ kr_sol := by
    rw [hkr_sol, meanRadiativeRate_eq_template M hmu Γsol hmean_sol]
    unfold NCVR.nonradiativeRate NCVR.absSq
    exact mul_nonneg (mul_nonneg (le_of_lt M.C_pos) (sq_nonneg ‖M.b‖))
      (variance_nonneg Γsol)
  have hkrlt : kr_sol < kr_agg := by
    rw [hkr_sol, hkr_agg]
    exact meanRadiativeRate_lt_of_variance_lt M hmu hb Γsol Γagg
      hmean_sol hmean_agg hvar
  have hmeansol_lt : meanRadiativeRate M Γsol < meanRadiativeRate M Γagg :=
    meanRadiativeRate_lt_of_variance_lt M hmu hb Γsol Γagg
      hmean_sol hmean_agg hvar
  have hmean_nonneg : 0 ≤ meanRadiativeRate M Γsol := by
    rw [meanRadiativeRate_eq_template M hmu Γsol hmean_sol]
    unfold NCVR.nonradiativeRate NCVR.absSq
    exact mul_nonneg (mul_nonneg (le_of_lt M.C_pos) (sq_nonneg ‖M.b‖))
      (variance_nonneg Γsol)
  refine ⟨?_, ?_, ?_, ?_, ⟨hkr_nonneg, hkrlt⟩, ⟨hknr_pos, hknr_lt⟩, ?_, ?_⟩
  · intro Q
    exact radiativeRate_eq_template M hmu Q
  · intro Q hQ
    exact radiativeRate_pos_via_template M hmu hb hQ
  · exact meanRadiativeRate_eq_template M hmu Γsol hmean_sol
  · exact meanRadiativeRate_eq_template M hmu Γagg hmean_agg
  · exact quantumYield_lt_of_both hkr_nonneg hkrlt hknr_nonneg hknr_lt
  · exact quantumYield_lt_of_both hmean_nonneg hmeansol_lt hknr_nonneg hknr_lt

/-- **Consistency reduction to the left theorem.**
When the radiative input is shared (`kr` equal for both environments) with
`kr > 0`, the composed-yield comparison is exactly the left interface's
theorem `NCVR.quantumYield_increases`. -/
theorem composedYield_shared_lt {kr γ V Wagg Wsol : ℝ}
    (hkr : 0 < kr) (hγ : 0 < γ) (hV : V ≠ 0)
    (hWagg : 0 ≤ Wagg) (hWlt : Wagg < Wsol) :
    composedYield kr γ V Wsol < composedYield kr γ V Wagg := by
  unfold composedYield
  exact NCVR.quantumYield_increases hkr
    (NCVR.nonradiativeRate_nonnegative_aux (le_of_lt hγ) hWagg)
    (NCVR.nonradiativeRate_aggregation_lt hγ hV hWagg hWlt)

/-- **Compatibility boundary / exclusion point.**
The composition conclusion of `ChemRelation.Result` is conditional on both
channels moving favorably.  If the radiative rate is allowed to differ across
environments as the Condon-dark Herzberg–Teller law permits (variance `1`
versus `4`), the left-interface aggregation reasoning fails: with
`Wagg = 1 < 2 = Wsol` (so `k_nr,agg < k_nr,sol`) and `C = 1, b = 1, γ = 1,
V = 1`, the aggregated environment (`twoPointEnv`, variance `1`, mean
radiative rate `1`) has composed yield `1/2`, while the solvent environment
(`fourPointEnv`, variance `4`, mean radiative rate `4`) has composed yield
`2/3`; hence `Φ_agg < Φ_sol`, the opposite of what a shared-`k_r` argument
would give.  This isolates the essential role of the shared-radiative-rate
hypothesis of the left artifact and shows the two theories are not
interchangeable outside the bridge. -/
theorem boundary_exclusion_point :
    NCVR.nonradiativeRate 1 1 1 < NCVR.nonradiativeRate 1 1 2 ∧
    HTVIB.twoPointEnv.variance = 1 ∧ fourPointEnv.variance = 4 ∧
    meanRadiativeRate HTVIB.witnessModel HTVIB.twoPointEnv = 1 ∧
    meanRadiativeRate HTVIB.witnessModel fourPointEnv = 4 ∧
    composedYield 1 1 1 1 = (1 : ℝ) / 2 ∧
    composedYield 4 1 1 2 = (2 : ℝ) / 3 ∧
    composedYield 1 1 1 1 < composedYield 4 1 1 2 := by
  refine ⟨?_, HTVIB.twoPointEnv_variance, fourPointEnv_variance,
    witness_meanRadiativeRate_twoPoint, witness_meanRadiativeRate_fourPoint,
    ?_, ?_, ?_⟩
  · unfold NCVR.nonradiativeRate NCVR.absSq
    norm_num
  · unfold composedYield NCVR.quantumYield NCVR.nonradiativeRate NCVR.absSq
    norm_num
  · unfold composedYield NCVR.quantumYield NCVR.nonradiativeRate NCVR.absSq
    norm_num
  · unfold composedYield NCVR.quantumYield NCVR.nonradiativeRate NCVR.absSq
    norm_num

/-- **Non-empty concrete witness (numerical values).**
At the right witness model `HTVIB.witnessModel` (`C = 1`, `μ₀ = 0`, `b = 1`):
the solvent environment `HTVIB.twoPointEnv` has variance `1` and ensemble
mean radiative rate `1`; the aggregated environment `fourPointEnv` has
variance `4` and ensemble mean radiative rate `4`.  With `γ = 1`, `V = 1`,
`Wagg = 1`, `Wsol = 2`, the nonradiative rates are `k_nr,agg = 1 < 2 = k_nr,sol`
and the composed yields are `1/3` (sol) and `4/5` (agg), strictly increasing. -/
theorem witness_concrete :
    meanRadiativeRate HTVIB.witnessModel HTVIB.twoPointEnv = 1 ∧
    meanRadiativeRate HTVIB.witnessModel fourPointEnv = 4 ∧
    NCVR.nonradiativeRate 1 1 1 = 1 ∧
    NCVR.nonradiativeRate 1 1 2 = 2 ∧
    composedYield 1 1 1 2 = (1 : ℝ) / 3 ∧
    composedYield 4 1 1 1 = (4 : ℝ) / 5 ∧
    composedYield 1 1 1 2 < composedYield 4 1 1 1 := by
  have h1 := witness_meanRadiativeRate_twoPoint
  have h4 := witness_meanRadiativeRate_fourPoint
  have hk1 : NCVR.nonradiativeRate 1 1 1 = 1 := by
    unfold NCVR.nonradiativeRate NCVR.absSq
    norm_num
  have hk2 : NCVR.nonradiativeRate 1 1 2 = 2 := by
    unfold NCVR.nonradiativeRate NCVR.absSq
    norm_num
  have hy1 : composedYield 1 1 1 2 = (1 : ℝ) / 3 := by
    unfold composedYield
    rw [hk2]
    unfold NCVR.quantumYield
    norm_num
  have hy2 : composedYield 4 1 1 1 = (4 : ℝ) / 5 := by
    unfold composedYield
    rw [hk1]
    unfold NCVR.quantumYield
    norm_num
  exact ⟨h1, h4, hk1, hk2, hy1, hy2, by rw [hy1, hy2]; norm_num⟩

/-- **Non-empty concrete instance of `ChemRelation.Result`.**
All hypotheses of `ChemRelation.Result` are instantiated at
`M = HTVIB.witnessModel`, `γ = 1`, `V = 1`, `Γsol = HTVIB.twoPointEnv`,
`Γagg = fourPointEnv`, `Wagg = 1`, `Wsol = 2`, `kr_sol = 1`, `kr_agg = 4`;
in particular the conclusion `composedYield 1 1 1 2 < composedYield 4 1 1 1`
is obtained from `ChemRelation.Result` itself (not merely by `norm_num`). -/
theorem witness_Result_instance :
    composedYield 1 1 1 2 < composedYield 4 1 1 1 := by
  have hR := Result (E := ℝ) HTVIB.witnessModel 1 1 1 4
    HTVIB.twoPointEnv fourPointEnv
    HTVIB.witnessModel_condonDark HTVIB.witnessModel_b_ne_zero
    (by norm_num) (by norm_num)
    HTVIB.twoPointEnv_mean fourPointEnv_mean
    (by rw [HTVIB.twoPointEnv_variance, fourPointEnv_variance]; norm_num)
    1 2 (by norm_num) (by norm_num)
    (by
      refine ⟨?_, ?_⟩
      · show (1 : ℝ) = meanRadiativeRate HTVIB.witnessModel HTVIB.twoPointEnv
        exact witness_meanRadiativeRate_twoPoint.symm
      · show (4 : ℝ) = meanRadiativeRate HTVIB.witnessModel fourPointEnv
        exact witness_meanRadiativeRate_fourPoint.symm)
  exact hR.2.2.2.2.2.2.1

end

end ChemRelation