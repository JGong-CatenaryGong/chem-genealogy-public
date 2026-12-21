/-
Relation statements for TH-000226 (NEVPT2 Dyall-Hamiltonian Nonzero-Denominator
Condition) ↔ TH-000253 (Nonadiabatic Crossing and Funnel Dynamics).

All statements are relative to the product candidate space `JointDatum` and to
the tested candidate bridges recorded in `report.json` (`BR-TERM-GAMMA`,
`BR-EXCITATION-SWEEP`, `BR-COUPLING-V`, `BR-DENOM-HBAR-ALPHA`).  No bridge is
assumed anywhere in this file: every bridge predicate is only *tested*, and the
tests that fail are recorded as exclusion lemmas.

* **S1 `termEnergy_eq`** — the single-perturber NEVPT2 second-order summand in
  closed form `v² / (E₀ − E_μ^(0))`.
* **S2 `left_main` / `right_main`** — the projections of the left main theorem
  `NEVPT2.nevpt2_nonzero_denominator_condition` and of the right summary
  `AIEDYN.funnel_model_summary` onto any joint datum.
* **S3 `no_term_equals_gamma`** — **exclusion point:** under the left threshold
  hypothesis every NEVPT2 second-order summand is `≤ 0`, whereas the
  Landau–Zener exponent is `> 0`; hence no summand can equal `γ`.
* **S4 `no_static_excitation_as_sweep`** — **exclusion point:** the left
  excitation energy is a static real number whose would-be time derivative is
  `0`, so it cannot be the right sweep rate `α` with `|α| > 0`.
* **S5 `dim_left_term_ne_right_exponent` /
  `rightExponentDimension_eq_dimensionless`** — **exclusion point:** the
  `V² / Δ` shape analogy is dimensionally inhomogeneous: a left summand carries
  dimension `energy` while `γ` is dimensionless; the denominator `E₀ − E_μ^(0)`
  (dimension `energy`) cannot be identified with `ħ|α|` (dimension `energy²`).
* **S6 boundary points:** the left strict-threshold boundary (intruder
  zero-denominator at `EA_N = minᵢ |εᵢ|`, quoted from the left interface) and
  the right degenerate boundary `V = 0` (where `γ = 0` and `p = 0`).
* **S7 `jointWitness` / `witness`** — a concrete non-empty joint witness in
  which both main results hold simultaneously:
  `M = NEVPT2.witnessModel`, `P = NEVPT2.witnessPerturber`,
  `V = ħ = α = 1`, `ν = 2`; then `E₀ − E_μ^(0) = −1` and `γ = 2π`.

The main declaration `ChemRelation.Result` bundles these facts.  The negative
conclusion of the study (no substantive relation is established) is recorded in
`report.json` with `status = not_established`; it is a statement about the
enumerated candidate space, not a claim of physical irrelevance.

本文件给出关系研究的逐条陈述与证明，全部相对于 `report.json` 中的乘积候选空间
`JointDatum` 与被检验的候选桥；结论为：两侧主定理可同时实例化（联合可满足、非空），
但三条最自然的桥（二阶项 ↔ LZ 指数、静态激发能 ↔ 扫描速率、`V²/Δ` 形状 ↔ 量纲）
均被排除，未建立任何实质关系。
-/
import Definitions

namespace ChemRelation

noncomputable section

open ChemLean.Kernel

/-! ### S1: the single-perturber NEVPT2 second-order summand -/

/-- Closed form of the `Unit`-indexed NEVPT2 second-order summand:
`termEnergy J v = v² / (E₀ − E_μ^(0))`. -/
theorem termEnergy_eq (J : JointDatum) (v : ℝ) :
    termEnergy J v = v ^ 2 / (J.M.referenceEnergy - J.P.configEnergy) := by
  unfold termEnergy NEVPT2.secondOrderEnergy
  simp

/-! ### S2: projections of the two accepted main results -/

/-- Left projection: on every joint datum the left main theorem
`NEVPT2.nevpt2_nonzero_denominator_condition` yields a nonzero, strictly
negative denominator `E₀ − E_μ^(0)` and a strictly positive zeroth-order
excitation energy. -/
theorem left_main (J : JointDatum) :
    J.M.referenceEnergy - J.P.configEnergy ≠ 0 ∧
      0 < J.P.configEnergy - J.M.referenceEnergy :=
  NEVPT2.nevpt2_nonzero_denominator_condition J.M J.hEA J.P J.hExt

/-- The left zeroth-order excitation energy `E_μ^(0) − E₀` is strictly positive
on every joint datum. -/
theorem left_excitation_pos (J : JointDatum) :
    0 < J.P.configEnergy - J.M.referenceEnergy :=
  NEVPT2.excitationEnergy_pos_of_ea_lt_minCore J.M J.hEA J.P J.hExt

/-- The Left second-order denominator `E₀ − E_μ^(0)` is strictly negative on
every joint datum. -/
theorem left_denominator_neg (J : JointDatum) :
    J.M.referenceEnergy - J.P.configEnergy < 0 := by
  have h := left_excitation_pos J
  linarith

/-- Right projection: on every joint datum the right summary
`AIEDYN.funnel_model_summary` yields a positive Landau–Zener exponent, a
positive per-attempt passage probability and a positive effective funnel
hazard. -/
theorem right_main (J : JointDatum) :
    0 < AIEDYN.gammaOf J.V J.hbar J.alpha ∧
      0 < AIEDYN.passageProb (AIEDYN.gammaOf J.V J.hbar J.alpha) ∧
      0 < AIEDYN.funnelHazard J.nu (AIEDYN.gammaOf J.V J.hbar J.alpha) := by
  have hγ : 0 < AIEDYN.gammaOf J.V J.hbar J.alpha :=
    AIEDYN.gammaOf_pos J.hV J.hhbar J.halpha
  exact ⟨hγ,
    AIEDYN.passageProb_pos hγ,
    AIEDYN.funnelHazard_pos J.hnu hγ⟩

/-! ### S3: exclusion of BR-TERM-GAMMA on sign grounds -/

/-- Every single-perturber NEVPT2 second-order summand is nonpositive on a
joint datum (the denominator is strictly negative). -/
theorem termEnergy_nonpos (J : JointDatum) (v : ℝ) : termEnergy J v ≤ 0 := by
  rw [termEnergy_eq]
  exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg v) (le_of_lt (left_denominator_neg J))

/-- With a nonzero amplitude the summand is strictly negative. -/
theorem termEnergy_neg (J : JointDatum) {v : ℝ} (hv : v ≠ 0) : termEnergy J v < 0 := by
  rw [termEnergy_eq]
  exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero hv) (left_denominator_neg J)

/-- **Exclusion point BR-TERM-GAMMA.**  For every joint datum and every real
amplitude `v` (in particular `v = 0`), the NEVPT2 second-order summand
`v²/(E₀ − E_μ^(0))` is never equal to the Landau–Zener exponent `γ > 0`. -/
theorem no_term_equals_gamma (J : JointDatum) (v : ℝ) :
    termEnergy J v ≠ AIEDYN.gammaOf J.V J.hbar J.alpha := by
  intro h
  have h1 : termEnergy J v ≤ 0 := termEnergy_nonpos J v
  have h2 : 0 < AIEDYN.gammaOf J.V J.hbar J.alpha :=
    AIEDYN.gammaOf_pos J.hV J.hhbar J.halpha
  linarith

/-- The candidate bridge `BR-TERM-GAMMA` is empty on every joint datum. -/
theorem not_termEqualsGamma (J : JointDatum) (v : ℝ) : ¬ TermEqualsGamma J v :=
  no_term_equals_gamma J v

/-! ### S4: exclusion of BR-EXCITATION-SWEEP on time-structure grounds -/

/-- The left zeroth-order excitation energy, viewed as a function of a would-be
time variable, is constant, so its derivative vanishes identically. -/
theorem excitation_deriv_zero (J : JointDatum) :
    deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 = 0 := by
  simp

/-- **Exclusion point BR-EXCITATION-SWEEP.**  The static left excitation energy
has zero time derivative and therefore cannot be the right sweep rate `α`,
which satisfies `|α| > 0`. -/
theorem no_static_excitation_as_sweep (J : JointDatum) :
    deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 = 0 ∧
      deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 ≠ J.alpha := by
  refine ⟨excitation_deriv_zero J, ?_⟩
  rw [excitation_deriv_zero J]
  intro h
  have hα : J.alpha ≠ 0 := abs_pos.mp J.halpha
  exact hα h.symm

/-- The candidate bridge `BR-EXCITATION-SWEEP` is empty on every joint datum. -/
theorem not_excitationAsSweepRate (J : JointDatum) : ¬ ExcitationAsSweepRate J := by
  intro h
  exact (no_static_excitation_as_sweep J).2 h

/-! ### S5: dimensional obstruction to the `V² / Δ` shape analogy -/

/-- The right Landau–Zener exponent is dimensionless:
`2·energy − (action + (energy − time)) = 0`. -/
theorem rightExponentDimension_eq_dimensionless :
    rightExponentDimension = ChemLean.Kernel.Dimension.dimensionless := by
  decide

/-- A left second-order summand carries the dimension `energy`. -/
theorem leftSecondOrderTermDimension_eq_energy :
    leftSecondOrderTermDimension = ChemLean.Kernel.Dimension.energy := by
  decide

/-- **Exclusion point BR-TERM-GAMMA (dimensional form).**  A left second-order
summand has dimension `energy` while the Landau–Zener exponent is
dimensionless: the formal shape `V² / Δ` is not dimensionally homogeneous
across the two interfaces. -/
theorem dim_left_term_ne_right_exponent :
    leftSecondOrderTermDimension ≠ rightExponentDimension := by
  decide

/-- **Exclusion point BR-DENOM-HBAR-ALPHA.**  The left denominator
`E₀ − E_μ^(0)` has dimension `energy`, whereas the right denominator `ħ|α|`
has dimension `energy²`; they cannot be identified. -/
theorem dim_left_denominator_ne_right_denominator :
    leftEnergyDimension ≠ rightExponentDenominatorDimension := by
  decide

/-- The left energy dimension is not the right exponent's dimensionless unit. -/
theorem dim_left_energy_ne_dimensionless :
    leftEnergyDimension ≠ ChemLean.Kernel.Dimension.dimensionless := by
  decide

/-- The sweep rate has dimension `energy / time`, not `energy`: the left
excitation energy cannot be identified with `α`. -/
theorem dim_sweepRate_ne_energy : sweepRateDimension ≠ leftEnergyDimension := by
  decide

/-! ### S5b: the only shared formal features (evenness and a free amplitude) -/

/-- Both formulas depend on the coupling amplitude only through its square:
the left second-order summand is even in `v`.  This is the only formal parallel
between the two interfaces (`V ↦ V²`), and it is generic to second-order
perturbation theory; it identifies no symbol. -/
theorem termEnergy_neg_amplitude (J : JointDatum) (v : ℝ) :
    termEnergy J (-v) = termEnergy J v := by
  rw [termEnergy_eq, termEnergy_eq]
  ring

/-- The right Landau–Zener exponent is even in the coupling `V`. -/
theorem gammaOf_neg_coupling (V hbar alpha : ℝ) :
    AIEDYN.gammaOf (-V) hbar alpha = AIEDYN.gammaOf V hbar alpha := by
  unfold AIEDYN.gammaOf
  ring

/-- The left amplitude is a free parameter: for every nonpositive real number
`r` there is an amplitude `v` whose second-order summand equals `r`.  Nothing in
the left interface ties the amplitude to the right coupling or to `γ`. -/
theorem termEnergy_surjective_nonpos (J : JointDatum) {r : ℝ} (hr : r ≤ 0) :
    ∃ v : ℝ, termEnergy J v = r := by
  have hd : J.M.referenceEnergy - J.P.configEnergy < 0 := left_denominator_neg J
  have hnonneg : 0 ≤ r * (J.M.referenceEnergy - J.P.configEnergy) :=
    mul_nonneg_of_nonpos_of_nonpos hr (le_of_lt hd)
  refine ⟨Real.sqrt (r * (J.M.referenceEnergy - J.P.configEnergy)), ?_⟩
  rw [termEnergy_eq, Real.sq_sqrt hnonneg]
  have hdne : J.M.referenceEnergy - J.P.configEnergy ≠ 0 := ne_of_lt hd
  field_simp

/-- The only shared layer of the two accepted artifacts is the kernel
convention/unit infrastructure: both record their conventions as
`ChemLean.Kernel.QuantityConvention` and their units as `ChemLean.Kernel.SIUnit`
(with `NEVPT2.nevpt2EnergyUnit = ChemLean.Kernel.SIUnit.joule`).  This is a
syntactic convention, not a theory-level bridge. -/
theorem kernel_convention_shared :
    (NEVPT2.nevpt2Convention : ChemLean.Kernel.QuantityConvention).symbol =
        "E^(0), E^(2)" ∧
      (AIEDYN.exponentConvention : ChemLean.Kernel.QuantityConvention).symbol = "γ" ∧
      NEVPT2.nevpt2EnergyUnit = ChemLean.Kernel.SIUnit.joule ∧
      (AIEDYN.dimensionlessUnit :
          ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.dimensionless).toSI = 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  norm_num [AIEDYN.dimensionlessUnit]

/-! ### S6: boundary points of both sides -/

/-- Left boundary (quoted from the accepted left interface): at the sharp
threshold `EA_N = minᵢ |εᵢ|` the strict hypothesis fails and a concrete external
perturber has a zero denominator (an intruder state). -/
theorem left_boundary :
    ¬ NEVPT2.thresholdModel.electronAffinity < NEVPT2.thresholdModel.minCoreMagnitude ∧
      NEVPT2.thresholdModel.referenceEnergy - NEVPT2.thresholdPerturber.configEnergy = 0 :=
  NEVPT2.threshold_intruder_zero_denominator

/-- Right boundary: at `V = 0` the Landau–Zener exponent vanishes, so the right
summary's hypothesis `V ≠ 0` is sharp. -/
theorem right_boundary_gamma : AIEDYN.gammaOf 0 1 1 = 0 := by
  unfold AIEDYN.gammaOf
  norm_num

/-- Right boundary: at `V = 0` the per-attempt passage probability vanishes. -/
theorem right_boundary_passage : AIEDYN.passageProb 0 = 0 := by
  unfold AIEDYN.passageProb AIEDYN.pdia
  simp

/-! ### S7: concrete non-vacuity witness -/

/-- The concrete joint witness: the left witness model and perturber of the
accepted left artifact (`NEVPT2.witnessModel`, `NEVPT2.witnessPerturber`, with
`ε_core = −2`, `ε_virt = +1`, `EA_N = 1 < 2 = minᵢ|εᵢ|`) paired with the right
parameters `V = ħ = α = 1`, `ν = 2`. -/
noncomputable def jointWitness : JointDatum where
  M := NEVPT2.witnessModel
  P := NEVPT2.witnessPerturber
  hExt := NEVPT2.witnessPerturber_external
  hEA := NEVPT2.witness_ea_lt_minCore
  V := 1
  hbar := 1
  alpha := 1
  nu := 2
  hV := by norm_num
  hhbar := by norm_num
  halpha := by norm_num
  hnu := by norm_num

/-- At the joint witness the left denominator is exactly `−1`. -/
theorem witness_denominator :
    jointWitness.M.referenceEnergy - jointWitness.P.configEnergy = -1 := by
  change NEVPT2.witnessModel.referenceEnergy - NEVPT2.witnessPerturber.configEnergy = -1
  exact NEVPT2.witness_denominator_eq

/-- At the joint witness the Landau–Zener exponent is exactly `2π`. -/
theorem witness_gamma :
    AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha = 2 * Real.pi := by
  change AIEDYN.gammaOf 1 1 1 = 2 * Real.pi
  unfold AIEDYN.gammaOf
  norm_num

/-- The right summary `AIEDYN.funnel_model_summary` holds at the right factor of
the joint witness. -/
theorem witness_right_summary :
    0 < AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha ∧
      0 < AIEDYN.passageProb (AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha) ∧
      0 < AIEDYN.funnelHazard jointWitness.nu
        (AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha) := by
  rcases AIEDYN.funnel_model_summary jointWitness.hV jointWitness.hhbar jointWitness.halpha
      jointWitness.hnu with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨h1, h2, h8⟩

/-- **Concrete non-empty witness.**  On `jointWitness` both main results hold
simultaneously: the left denominator is `−1` (nonzero), the left excitation
energy is positive, the Landau–Zener exponent equals `2π` and is positive, and
the right passage probability and funnel hazard are positive. -/
theorem witness :
    jointWitness.M.referenceEnergy - jointWitness.P.configEnergy = -1 ∧
      (jointWitness.M.referenceEnergy - jointWitness.P.configEnergy ≠ 0 ∧
        0 < jointWitness.P.configEnergy - jointWitness.M.referenceEnergy) ∧
      AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha = 2 * Real.pi ∧
      (0 < AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha ∧
        0 < AIEDYN.passageProb (AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha) ∧
        0 < AIEDYN.funnelHazard jointWitness.nu
          (AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha)) := by
  refine ⟨witness_denominator, left_main jointWitness, witness_gamma, right_main jointWitness⟩

/-- The product candidate space is inhabited: there exists a joint datum on
which both the left main theorem and the right summary hold together. -/
theorem jointly_satisfiable :
    ∃ J : JointDatum,
      (J.M.referenceEnergy - J.P.configEnergy ≠ 0 ∧
        0 < J.P.configEnergy - J.M.referenceEnergy) ∧
      (0 < AIEDYN.gammaOf J.V J.hbar J.alpha ∧
        0 < AIEDYN.passageProb (AIEDYN.gammaOf J.V J.hbar J.alpha) ∧
        0 < AIEDYN.funnelHazard J.nu (AIEDYN.gammaOf J.V J.hbar J.alpha)) :=
  ⟨jointWitness, left_main jointWitness, right_main jointWitness⟩

/-! ### The relation result -/

/-- The full formally verified content of this relation study.

Relative to the product candidate space `JointDatum`, the study establishes:
(i) both accepted main results project onto every joint datum and the space is
inhabited (no refutation, no mutual exclusion);
(ii) three natural candidate bridges are excluded: the second-order summand is
never the Landau–Zener exponent (sign, S3; dimension, S5), the static left
excitation energy is never the nonzero sweep rate `α` (S4), and `E₀ − E_μ^(0)`
is never `ħ|α|` (dimension, S5);
(iii) both theories have sharp but unrelated boundary points (S6);
(iv) a concrete joint witness (S7).

No identification, implication, equivalence, composition or limit relation
between the two theories is asserted; see `report.json` (`not_established`). -/
structure Claim : Prop where
  /-- S2a. Left main theorem on every joint datum. -/
  left_main : ∀ J : JointDatum,
      J.M.referenceEnergy - J.P.configEnergy ≠ 0 ∧
        0 < J.P.configEnergy - J.M.referenceEnergy
  /-- S2b. Right summary on every joint datum. -/
  right_main : ∀ J : JointDatum,
      0 < AIEDYN.gammaOf J.V J.hbar J.alpha ∧
        0 < AIEDYN.passageProb (AIEDYN.gammaOf J.V J.hbar J.alpha) ∧
        0 < AIEDYN.funnelHazard J.nu (AIEDYN.gammaOf J.V J.hbar J.alpha)
  /-- S3. Exclusion of BR-TERM-GAMMA on sign grounds. -/
  no_term_equals_gamma : ∀ (J : JointDatum) (v : ℝ),
      termEnergy J v ≠ AIEDYN.gammaOf J.V J.hbar J.alpha
  /-- S4. Exclusion of BR-EXCITATION-SWEEP on time-structure grounds. -/
  no_static_excitation_as_sweep : ∀ (J : JointDatum),
      deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 = 0 ∧
        deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 ≠ J.alpha
  /-- S5. Dimensional obstruction to the `V²/Δ` shape analogy. -/
  dim_left_term_ne_right_exponent :
      leftSecondOrderTermDimension ≠ rightExponentDimension
  /-- S5b. `γ` is dimensionless. -/
  dim_right_exponent :
      rightExponentDimension = ChemLean.Kernel.Dimension.dimensionless
  /-- S5c. The two denominators (`E₀ − E_μ^(0)` vs `ħ|α|`) differ in dimension. -/
  dim_denominators_differ :
      leftEnergyDimension ≠ rightExponentDenominatorDimension
  /-- S5b. The only shared formal feature: both sides depend on the coupling
      only through its square. -/
  even_in_amplitude : ∀ (J : JointDatum) (v : ℝ), termEnergy J (-v) = termEnergy J v
  /-- S5b. The Landau–Zener exponent is even in the coupling `V`. -/
  gamma_even : ∀ (V hbar alpha : ℝ),
      AIEDYN.gammaOf (-V) hbar alpha = AIEDYN.gammaOf V hbar alpha
  /-- S5b. The left amplitude is a free parameter (every nonpositive summand
      value is attainable), so the left interface never ties it to `γ`. -/
  term_amplitude_free : ∀ (J : JointDatum) {r : ℝ}, r ≤ 0 → ∃ v : ℝ, termEnergy J v = r
  /-- S5d. The shared kernel convention/unit layer (syntactic, not a bridge). -/
  kernel_layer :
      (NEVPT2.nevpt2Convention : ChemLean.Kernel.QuantityConvention).symbol =
          "E^(0), E^(2)" ∧
        (AIEDYN.exponentConvention : ChemLean.Kernel.QuantityConvention).symbol = "γ" ∧
        NEVPT2.nevpt2EnergyUnit = ChemLean.Kernel.SIUnit.joule ∧
        (AIEDYN.dimensionlessUnit :
            ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.dimensionless).toSI = 1
  /-- S6a. Left threshold boundary: intruder zero-denominator at `EA_N = minᵢ|εᵢ|`. -/
  left_boundary :
      ¬ NEVPT2.thresholdModel.electronAffinity < NEVPT2.thresholdModel.minCoreMagnitude ∧
        NEVPT2.thresholdModel.referenceEnergy - NEVPT2.thresholdPerturber.configEnergy = 0
  /-- S6b. Right degenerate boundary: `V = 0` kills `γ`. -/
  right_boundary_gamma : AIEDYN.gammaOf 0 1 1 = 0
  /-- S6c. Right degenerate boundary: `V = 0` kills the passage probability. -/
  right_boundary_passage : AIEDYN.passageProb 0 = 0
  /-- S7a. Joint witness denominator value. -/
  witness_denominator :
      jointWitness.M.referenceEnergy - jointWitness.P.configEnergy = -1
  /-- S7b. Joint witness Landau–Zener exponent value. -/
  witness_gamma :
      AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha = 2 * Real.pi
  /-- S7c. The candidate space is inhabited. -/
  jointly_satisfiable : ∃ J : JointDatum,
      (J.M.referenceEnergy - J.P.configEnergy ≠ 0 ∧
        0 < J.P.configEnergy - J.M.referenceEnergy) ∧
      (0 < AIEDYN.gammaOf J.V J.hbar J.alpha ∧
        0 < AIEDYN.passageProb (AIEDYN.gammaOf J.V J.hbar J.alpha) ∧
        0 < AIEDYN.funnelHazard J.nu (AIEDYN.gammaOf J.V J.hbar J.alpha))

/-- **Main declaration** `ChemRelation.Result`.

The formally verified relation content between TH-000226 (NEVPT2
Dyall-Hamiltonian nonzero-denominator condition) and TH-000253 (nonadiabatic
crossing and funnel dynamics): product-space co-satisfiability with a concrete
witness, exclusion of the three tested candidate bridges, and boundary points —
no substantive relation is established (`report.json`: `not_established`). -/
theorem Result : Claim where
  left_main := left_main
  right_main := right_main
  no_term_equals_gamma := no_term_equals_gamma
  no_static_excitation_as_sweep := no_static_excitation_as_sweep
  dim_left_term_ne_right_exponent := dim_left_term_ne_right_exponent
  dim_right_exponent := rightExponentDimension_eq_dimensionless
  dim_denominators_differ := dim_left_denominator_ne_right_denominator
  even_in_amplitude := termEnergy_neg_amplitude
  gamma_even := gammaOf_neg_coupling
  term_amplitude_free := fun J _r hr => termEnergy_surjective_nonpos J hr
  kernel_layer := kernel_convention_shared
  left_boundary := left_boundary
  right_boundary_gamma := right_boundary_gamma
  right_boundary_passage := right_boundary_passage
  witness_denominator := witness_denominator
  witness_gamma := witness_gamma
  jointly_satisfiable := jointly_satisfiable

end

end ChemRelation