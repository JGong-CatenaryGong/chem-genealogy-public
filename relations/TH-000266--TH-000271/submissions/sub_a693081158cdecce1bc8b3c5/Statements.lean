import Proofs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Main Relation Statement, Boundary Lemmas, and Concrete Witnesses

Primary declaration: `ChemRelation.Result` (`conditionalComposition` between
TH-000266 (`NPT`) and TH-000271 (`ONREC`)).

Also proved here:

* `ChemRelation.Result_of_primary_hypotheses` — the same `ResultStatement` under the
  exact 15 regularity hypotheses of Left's `NPT.npt_fluctuation_response`;
* `ChemRelation.bridgeFailure_negativeDiagonal` — exclusion point where `BP1` fails:
  a symmetric negative scalar matrix (`L.IsSymm` holds, `hreciprocity` true) has
  negative entropy production and non-PSD symmetric part while Left's ideal-gas
  `Var(𝓗)` and `C_p` remain strictly positive;
* `ChemRelation.bridgeFailure_nonreciprocal` — exclusion point where `BP1` fails:
  `ONREC.positiveNonsymmetricMatrix` has nonnegative entropy production and PSD
  symmetric part while failing `L.IsSymm`, again with Left's `Var(𝓗)` and `C_p`
  strictly positive (Left's fluctuation positivity does not imply reciprocity);
* `ChemRelation.positivity_alone_not_reciprocity_with_npt` — joint non-implication
  record citing `ONREC.positivity_alone_does_not_prove_reciprocity`;
* `ChemRelation.dropping_time_scale_forces_tau_eq_one` — arithmetic face of the
  dimensional exclusion `BP5`: dropping `τ` (`τ` numerically `1`) forces `τ = 1`;
* `ChemRelation.Witness.idealGas_Result`, `ChemRelation.Witness.witness_Result`,
  `ChemRelation.Witness.witness_Result_of_dominated` — non-empty concrete witnesses
  instantiating `ChemRelation.Result` on the 1D classical ideal gas.
-/

open scoped Matrix BigOperators
open MeasureTheory Topology ChemLean.Kernel

namespace ChemRelation

/-- **Primary relation declaration (`ChemRelation.Result`, `conditionalComposition`).**

    For a classical NPT ensemble `F` with positive `V₀, kB, T`, fixed pressure `p`,
    `β = NPT.inverseTemperature kB T`, local domination regularity
    `R : F.DominatedRegularity V₀ β p s` (`BP3`, inherited from TH-000266), a finite
    nonempty force index type `ι`, and a phenomenological matrix `L` satisfying the
    explicit bridge `hbridge : bridgePremise L (F.heatCapacityP kB V₀ p T) τ` (`BP1`):

    * Left's fluctuation–response identities and nonnegativities hold, together with
      `0 ≤ C_p` and `C_p = Var(𝓗)/(kB T²)`;
    * on the bridged matrix `L`, Right's reciprocity `L.IsSymm` and second-law
      conclusions hold **without** separate `hreciprocity` or `hsecondLaw` premises
      (both are discharged inside the proof and fed into
      `ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main`);
    * `∀ X, 0 ≤ ONREC.entropyProduction L X` is structurally equivalent to
      `0 ≤ Var(𝓗)` and to `0 ≤ C_p`, with exact conversion factor `kB T² τ`;
    * the bridged matrix is invariant under `V₀ → c V₀` (`c ≠ 0`). -/
theorem Result {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : NPT.FiberedNPT) {V₀ β p kB T τ : ℝ} {s : Set ℝ} (L : Matrix ι ι ℝ)
    (R : F.DominatedRegularity V₀ β p s) (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = NPT.inverseTemperature kB T)
    (hbridge : bridgePremise L (F.heatCapacityP kB V₀ p T) τ) :
    ResultStatement F V₀ β p kB T τ L :=
  result F L R hkB hT hβ hbridge

/-- Equivalent primary-hypotheses form of `Result`: takes the explicit 15 hypotheses
    of `NPT.npt_fluctuation_response` instead of the bundled `DominatedRegularity`
    structure (all are discharged by `R` or on the ideal-gas witness). -/
theorem Result_of_primary_hypotheses
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : NPT.FiberedNPT) {V₀ β p kB T τ : ℝ} {s : Set ℝ} (L : Matrix ι ι ℝ)
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = NPT.inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V))
    (hτ : 0 < τ) (hbridge : bridgePremise L (F.heatCapacityP kB V₀ p T) τ) :
    ResultStatement F V₀ β p kB T τ L :=
  result_from_primary F L hV₀ hkB hT hβ hs hso hWpos h1 h2
    hInt0 hInt1 hInt2 hInner0 hInner1 hInner2 hτ hbridge

/-- Exclusion point 1 (`BP1` fails, `BP6` countermodel):
    `Lbad = diag(-1, -1)` IS symmetric (`L.IsSymm` holds) yet has negative entropy
    production on `fun _ => 1`, so both `∀ X, 0 ≤ σ` and `(symmetricPart L).PosSemidef`
    fail and `bridgePremise` fails, even though on the 1D ideal gas `0 < Var(𝓗)` and
    `0 < C_p`. Hence `Var(𝓗) ≥ 0` (or `C_p ≥ 0`) alone does not imply `∀ X, 0 ≤ σ L X`
    for an unbridged matrix, even a symmetric one. -/
theorem bridgeFailure_negativeDiagonal {m h V₀ p kB T τ : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p) (hkB : 0 < kB) (hT : 0 < T)
    (hτ : 0 < τ) :
    let F := NPT.idealGas1D m h
    let Lbad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ => (-1 : ℝ))
    Lbad.IsSymm ∧
    (¬ (∀ X : ONREC.ForceVector (Fin 2), 0 ≤ ONREC.entropyProduction Lbad X)) ∧
    (¬ (ONREC.symmetricPart Lbad).PosSemidef) ∧
    (¬ bridgePremise Lbad (F.heatCapacityP kB V₀ p T) τ) ∧
    0 < F.varEnthalpy V₀ (NPT.inverseTemperature kB T) p ∧
    0 < F.heatCapacityP kB V₀ p T := by
  dsimp only
  obtain ⟨_, _, hvarpos, _, hcpos⟩ :=
    NPT.idealGas1D_npt_response (m := m) (h := h) (V₀ := V₀) (p := p) (kB := kB) (T := T)
      hm hh hV₀ hp hkB hT
  have hσ_nonneg : ¬ (∀ X : ONREC.ForceVector (Fin 2),
      0 ≤ ONREC.entropyProduction (Matrix.diagonal (fun _ : Fin 2 => (-1 : ℝ))) X) := by
    intro h
    have h1 := h (fun _ => 1)
    rw [entropyProduction_diagonal (-1 : ℝ) (fun _ => 1)] at h1
    norm_num [Fin.sum_univ_two] at h1
  have hsymm : (Matrix.diagonal (fun _ : Fin 2 => (-1 : ℝ))).IsSymm :=
    Matrix.isSymm_diagonal _
  have hpsd : ¬ (ONREC.symmetricPart (Matrix.diagonal (fun _ : Fin 2 => (-1 : ℝ)))).PosSemidef := by
    intro hpsd
    exact hσ_nonneg ((ONREC.entropyProduction_nonneg_iff_symmetricPart_posSemidef _).mpr hpsd)
  have hbridge : ¬ bridgePremise (Matrix.diagonal (fun _ : Fin 2 => (-1 : ℝ)))
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ := by
    intro hb
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hb.1
    have hLval : (Matrix.diagonal (fun _ : Fin 2 => (-1 : ℝ))) 0 0 = -1 :=
      Matrix.diagonal_apply_eq _ 0
    have hRval : (heatCapacityOnsagerMatrix (Fin 2)
        ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ) 0 0 =
        (NPT.idealGas1D m h).heatCapacityP kB V₀ p T / τ := by
      unfold heatCapacityOnsagerMatrix
      exact Matrix.diagonal_apply_eq _ 0
    change (Matrix.diagonal (fun _ : Fin 2 => (-1 : ℝ))) 0 0 = _ at hentry
    rw [hLval, hRval] at hentry
    have hcpos' : 0 < (NPT.idealGas1D m h).heatCapacityP kB V₀ p T / τ := div_pos hcpos hτ
    linarith
  exact ⟨hsymm, hσ_nonneg, hpsd, hbridge, hvarpos, hcpos⟩

/-- Exclusion point 2 (`BP1` fails, `BP6` countermodel):
    `ONREC.positiveNonsymmetricMatrix` satisfies Right's second law (`∀ X, 0 ≤ σ`)
    and has PSD symmetric part, but is not symmetric (`¬ L.IsSymm`) and violates
    `bridgePremise`, while Left's ideal-gas `Var(𝓗)` and `C_p` are strictly positive.
    Together with `bridgeFailure_negativeDiagonal`, this proves that when `BP1` is
    removed, Left's variance/heat-capacity positivity and Right's
    `(σ ≥ 0, L.IsSymm)` conditions are logically independent. -/
theorem bridgeFailure_nonreciprocal {m h V₀ p kB T τ : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p) (hkB : 0 < kB) (hT : 0 < T)
    (_hτ : 0 < τ) :
    let F := NPT.idealGas1D m h
    (¬ ONREC.positiveNonsymmetricMatrix.IsSymm) ∧
    (∀ X : ONREC.ForceVector (Fin 2), 0 ≤ ONREC.entropyProduction ONREC.positiveNonsymmetricMatrix X) ∧
    (ONREC.symmetricPart ONREC.positiveNonsymmetricMatrix).PosSemidef ∧
    (¬ bridgePremise ONREC.positiveNonsymmetricMatrix (F.heatCapacityP kB V₀ p T) τ) ∧
    0 < F.varEnthalpy V₀ (NPT.inverseTemperature kB T) p ∧
    0 < F.heatCapacityP kB V₀ p T := by
  dsimp only
  obtain ⟨_, _, hvarpos, _, hcpos⟩ :=
    NPT.idealGas1D_npt_response (m := m) (h := h) (V₀ := V₀) (p := p) (kB := kB) (T := T)
      hm hh hV₀ hp hkB hT
  refine ⟨ONREC.positiveNonsymmetricMatrix_not_isSymm,
    ONREC.positiveNonsymmetricMatrix_entropyProduction_nonneg,
    ONREC.positiveNonsymmetricMatrix_symmetricPart_posSemidef, ?_, hvarpos, hcpos⟩
  intro hb
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hb.1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hLval : (ONREC.positiveNonsymmetricMatrix : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 2 := by
    norm_num [ONREC.positiveNonsymmetricMatrix]
  have hRval : (heatCapacityOnsagerMatrix (Fin 2)
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ) 0 1 = 0 := by
    unfold heatCapacityOnsagerMatrix
    exact Matrix.diagonal_apply_ne _ h01
  change (ONREC.positiveNonsymmetricMatrix : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _ at hentry
  rw [hLval, hRval] at hentry
  norm_num at hentry

/-- Non-implication summary citing Right's own `positivity_alone_does_not_prove_reciprocity`
    alongside Left's strictly positive ideal-gas variance and heat capacity. -/
theorem positivity_alone_not_reciprocity_with_npt {m h V₀ p kB T : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p) (hkB : 0 < kB) (hT : 0 < T) :
    ((∀ X : ONREC.ForceVector (Fin 2),
      0 ≤ ONREC.entropyProduction ONREC.positiveNonsymmetricMatrix X) ∧
      (ONREC.symmetricPart ONREC.positiveNonsymmetricMatrix).PosSemidef ∧
      ¬ ONREC.positiveNonsymmetricMatrix.IsSymm) ∧
    0 < (NPT.idealGas1D m h).varEnthalpy V₀ (NPT.inverseTemperature kB T) p ∧
    0 < (NPT.idealGas1D m h).heatCapacityP kB V₀ p T := by
  obtain ⟨_, _, hvarpos, _, hcpos⟩ :=
    NPT.idealGas1D_npt_response (m := m) (h := h) (V₀ := V₀) (p := p) (kB := kB) (T := T)
      hm hh hV₀ hp hkB hT
  exact ⟨ONREC.positivity_alone_does_not_prove_reciprocity, hvarpos, hcpos⟩

/-- Arithmetic content of exclusion `BP5`: replacing the time-scaled bridge
    `diag(C_p / τ)` by the naive unscaled `diag(C_p)` (so `BP1` forces equality)
    is only possible when `τ = 1` numerically (i.e., fixing `τ` to one second),
    provided `c_p ≠ 0` and `ι` is nonempty. It is never a dimensionless convention. -/
theorem dropping_time_scale_forces_tau_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {c_p τ : ℝ} (hc : c_p ≠ 0) (hτ : 0 < τ)
    (heq : Matrix.diagonal (fun _ : ι => c_p) = heatCapacityOnsagerMatrix ι c_p τ) :
    τ = 1 := by
  let i : ι := Classical.arbitrary ι
  have hentry := congrArg (fun M : Matrix ι ι ℝ => M i i) heq
  have hLval : (Matrix.diagonal (fun _ : ι => c_p)) i i = c_p :=
    Matrix.diagonal_apply_eq _ i
  have hRval : (heatCapacityOnsagerMatrix ι c_p τ) i i = c_p / τ := by
    unfold heatCapacityOnsagerMatrix
    exact Matrix.diagonal_apply_eq _ i
  change (Matrix.diagonal (fun _ : ι => c_p)) i i = (heatCapacityOnsagerMatrix ι c_p τ) i i at hentry
  rw [hLval, hRval] at hentry
  have hdiv : c_p / τ = c_p := hentry.symm
  have hmul : c_p = c_p * τ := (div_eq_iff (ne_of_gt hτ)).mp hdiv
  apply mul_left_cancel₀ hc
  rw [mul_one]
  exact hmul.symm

namespace Witness

/-- Non-emptiness of `Result`'s premise intersection for the 1D classical ideal gas
    at every choice of positive physical parameters and positive kinetic time `τ`:
    Left's `idealGas1D_dominatedRegularity` discharges `BP3`, and the diagonal
    matrix `heatCapacityOnsagerMatrix (Fin 2) C_p τ` satisfies `BP1` by `rfl`. -/
theorem idealGas_Result {m h V₀ p kB T τ : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p)
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ) :
    ResultStatement (NPT.idealGas1D m h) V₀ (NPT.inverseTemperature kB T) p kB T τ
      (heatCapacityOnsagerMatrix (Fin 2)
        ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ) ∧
    bridgePremise (heatCapacityOnsagerMatrix (Fin 2)
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ)
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ := by
  have hβ : 0 < NPT.inverseTemperature kB T := by
    unfold NPT.inverseTemperature
    positivity
  let R := NPT.idealGas1D_dominatedRegularity (V₀ := V₀) (p := p)
    (β := NPT.inverseTemperature kB T) hm hh hV₀ hβ hp
  have hb : bridgePremise (heatCapacityOnsagerMatrix (Fin 2)
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ)
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ := ⟨rfl, hτ⟩
  exact ⟨Result (NPT.idealGas1D m h) _ R hkB hT rfl hb, hb⟩

/-- Concrete non-vacuity witness with explicit numerical values:
    `m = h = V₀ = p = kB = T = τ = 1` (coherent SI numerical values), `ι = Fin 2`,
    bridged `L = diag(5/2, 5/2)`. All `ResultStatement` conclusions hold, and
    `⟨𝓗⟩ = 5/2`, `Var(𝓗) = 5/2 > 0`, `C_p = 5/2 > 0`, while `σ` at `X = (1, 1)`
    equals `5 > 0` (strictly positive entropy production, nonzero coupling
    coefficient, reciprocity and PSD both holding). -/
theorem witness_Result :
    let F := NPT.idealGas1D 1 1
    let L := heatCapacityOnsagerMatrix (Fin 2) (F.heatCapacityP 1 1 1 1) 1
    ResultStatement F 1 (NPT.inverseTemperature 1 1) 1 1 1 1 L ∧
    bridgePremise L (F.heatCapacityP 1 1 1 1) 1 ∧
    L = Matrix.diagonal (fun _ : Fin 2 => (5 : ℝ) / 2) ∧
    F.varEnthalpy 1 (NPT.inverseTemperature 1 1) 1 = (5 : ℝ) / 2 ∧
    F.heatCapacityP 1 1 1 1 = (5 : ℝ) / 2 ∧
    F.meanEnthalpy 1 (NPT.inverseTemperature 1 1) 1 = (5 : ℝ) / 2 ∧
    ONREC.entropyProduction L (fun _ => 1) = 5 := by
  dsimp only
  have hW := idealGas_Result (m := 1) (h := 1) (V₀ := 1) (p := 1)
    (kB := 1) (T := 1) (τ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hmean, hvar, _, hcp, _⟩ :=
    NPT.idealGas1D_npt_response (m := 1) (h := 1) (V₀ := 1) (p := 1) (kB := 1) (T := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmean hvar hcp
  have hLmat : heatCapacityOnsagerMatrix (Fin 2)
      ((NPT.idealGas1D 1 1).heatCapacityP 1 1 1 1) 1 =
      Matrix.diagonal (fun _ : Fin 2 => (5 : ℝ) / 2) := by
    unfold heatCapacityOnsagerMatrix
    rw [hcp]
    congr 1
    funext i
    norm_num
  refine ⟨hW.1, hW.2, hLmat, hvar, hcp, hmean, ?_⟩
  rw [hLmat, entropyProduction_diagonal ((5 : ℝ) / 2) (fun _ => 1)]
  norm_num [Fin.sum_univ_two]

/-- Second non-vacuity witness for the companion theorem `result_of_dominated`:
    instantiates `DominatedRegularity.npt_main` / `npt_fluctuation_response_of_dominated`
    on the ideal gas at arbitrary positive parameters with strictly positive `σ`. -/
theorem witness_Result_of_dominated {m h V₀ p kB T τ : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p)
    (hkB : 0 < kB) (hT : 0 < T) (hτ : 0 < τ) :
    let F := NPT.idealGas1D m h
    let L := heatCapacityOnsagerMatrix (Fin 2) (F.heatCapacityP kB V₀ p T) τ
    ResultStatement F V₀ (NPT.inverseTemperature kB T) p kB T τ L ∧
    0 < F.varEnthalpy V₀ (NPT.inverseTemperature kB T) p ∧
    0 < ONREC.entropyProduction L (fun _ => 1) := by
  dsimp only
  have hβ : 0 < NPT.inverseTemperature kB T := by
    unfold NPT.inverseTemperature
    positivity
  let R := NPT.idealGas1D_dominatedRegularity (V₀ := V₀) (p := p)
    (β := NPT.inverseTemperature kB T) hm hh hV₀ hβ hp
  have hb : bridgePremise (heatCapacityOnsagerMatrix (Fin 2)
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ)
      ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ := ⟨rfl, hτ⟩
  have hst := result_of_dominated (NPT.idealGas1D m h) _ R hkB hT rfl hb
  obtain ⟨_, _, hvarpos, _, hcpos⟩ :=
    NPT.idealGas1D_npt_response (m := m) (h := h) (V₀ := V₀) (p := p) (kB := kB) (T := T)
      hm hh hV₀ hp hkB hT
  have hσ := entropyProduction_heatCapacityOnsagerMatrix (ι := Fin 2)
    ((NPT.idealGas1D m h).heatCapacityP kB V₀ p T) τ (fun _ : Fin 2 => (1 : ℝ))
  simp only [one_pow] at hσ
  have hsum : (∑ _ : Fin 2, (1 : ℝ)) = 2 := by norm_num
  rw [hsum] at hσ
  refine ⟨hst, hvarpos, ?_⟩
  rw [hσ]
  have hcpos' : 0 < (NPT.idealGas1D m h).heatCapacityP kB V₀ p T / τ := div_pos hcpos hτ
  linarith

end Witness

end ChemRelation
