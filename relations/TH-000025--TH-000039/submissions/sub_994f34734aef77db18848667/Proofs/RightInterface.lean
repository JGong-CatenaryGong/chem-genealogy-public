/-
  ChemRelation — interface copy of the RIGHT endpoint theory (verbatim).

  Source / 来源:
    theory_no      = TH-000039
    theory_version = 3
    submission_id  = sub_ac7fe162f522d9c79053609c
    repo_path      = theories/TH-000039/v3/submissions/sub_ac7fe162f522d9c79053609c
    module_root    = ChemLean.Kernel (kernel-1.0.0), toolchain leanprover/lean4:v4.36.0

  This file is a *verbatim copy* of the accepted artifact's `Definitions.lean`,
  `Statements.lean` and `Proofs.lean` (the root aggregator `Theory.lean` and the
  audit-only module `Proofs/Audit.lean`, which contains `#print axioms`
  commands, are left out).  Declaration names and signatures are unchanged; only
  module wiring (the single-file relation layout) is new.  All Chinese/English
  docstrings are the original ones.

  本文件是已接受工件 `Definitions.lean`、`Statements.lean`、`Proofs.lean` 的逐字
  副本（仅省略根聚合模块 `Theory.lean` 与只含 `#print axioms` 的审计模块
  `Proofs/Audit.lean`）；声明名与签名未改动，只按关系任务的固定布局合并为单文件。
  中英文档注释均为原文。
-/
import ChemLean.Kernel.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum



/-! ### Source module `Definitions.lean` (verbatim body) / 源模块 `Definitions.lean`（逐字正文） -/


/-
  Stokes Shift (TH-000039) — model definitions.

  The Theory Card fixes a pair of equal-curvature harmonic surfaces on a single
  displaced coordinate:
      S₀(q) = λ q²,        S₁(q) = λ (q − 1)² + e₀₀,   λ > 0.
  Absorption is the vertical gap at q = 0, emission the vertical gap at q = 1,
  and the Stokes shift is their difference.  Every quantity below is a real
  number in one coherent energy unit; no unit conversion, no solvent model, and
  no excited-state reaction is introduced.

  The only shared-kernel concept reused here is `ChemLean.Kernel.QuantityConvention`
  (`ChemLean.Kernel.Units`), which records the symbol / unit / reference-state
  convention of the model.  No kernel concept is locally redefined.
-/

namespace StokesShift

/-! ### Shared-kernel convention -/

/-- Symbol, unit and reference-state convention of the declared model, recorded
    with the shared kernel `QuantityConvention` structure. -/
def stokesConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "ΔE_Stokes = E_abs − E_em = 2λ"
  unit := "one coherent energy unit shared by λ, e₀₀ and all energy gaps"
  reference := "S₀(0) = 0 at q = 0; S₁(1) = e₀₀ at q = 1; q dimensionless, displacement 1"

/-! ### Potential-energy surfaces -/

/-- Ground-state harmonic surface $S_0(q)=\lambda q^2$. -/
def groundSurface (lam q : ℝ) : ℝ :=
  lam * q ^ 2

/-- Excited-state harmonic surface $S_1(q)=\lambda(q-1)^2+e_{00}$ with the same
    curvature and a displacement of one dimensionless coordinate unit. -/
def excitedSurface (lam e00 q : ℝ) : ℝ :=
  lam * (q - 1) ^ 2 + e00

/-- Vertical (Franck–Condon) gap between two surfaces at configuration `q`. -/
def verticalGap (S0 S1 : ℝ → ℝ) (q : ℝ) : ℝ :=
  S1 q - S0 q

/-- Generic two-point Stokes shift: difference of the vertical gaps at the
    absorption and emission configurations, for arbitrary surfaces.  This is
    the relation-analysis interface; `stokesShift` is its declared-model
    specialisation. -/
def genericShift (S0 S1 : ℝ → ℝ) (qAbs qEm : ℝ) : ℝ :=
  verticalGap S0 S1 qAbs - verticalGap S0 S1 qEm

/-! ### Energies of the photophysical cycle -/

/-- Absorption energy $E_{abs}=S_1(0)-S_0(0)$ (vertical transition at the
    ground-state equilibrium configuration `q = 0`). -/
def absorptionEnergy (lam e00 : ℝ) : ℝ :=
  verticalGap (groundSurface lam) (excitedSurface lam e00) 0

/-- Emission energy $E_{em}=S_1(1)-S_0(1)$ (vertical transition at the relaxed
    excited-state equilibrium configuration `q = 1`). -/
def emissionEnergy (lam e00 : ℝ) : ℝ :=
  verticalGap (groundSurface lam) (excitedSurface lam e00) 1

/-- Zero–zero energy $E_{00}=S_1(1)-S_0(0)$, i.e. the gap between the two
    surface minima.  In the declared normalisation this equals the parameter
    `e00` (proved by `zeroZeroEnergy_eq_e00`). -/
def zeroZeroEnergy (lam e00 : ℝ) : ℝ :=
  excitedSurface lam e00 1 - groundSurface lam 0

/-- Stokes shift of the declared model: $E_{abs}-E_{em}$. -/
def stokesShift (lam e00 : ℝ) : ℝ :=
  genericShift (groundSurface lam) (excitedSurface lam e00) 0 1

/-- Excited-state relaxation energy: absorption energy measured from the
    zero–zero energy, $E_{abs}-E_{00}$. -/
def excitedRelaxation (lam e00 : ℝ) : ℝ :=
  absorptionEnergy lam e00 - zeroZeroEnergy lam e00

/-- Ground-state relaxation energy: zero–zero energy measured from the
    emission energy, $E_{00}-E_{em}$. -/
def groundRelaxation (lam e00 : ℝ) : ℝ :=
  zeroZeroEnergy lam e00 - emissionEnergy lam e00

/-- Reorganisation energy of the declared model, identified on the excited
    state side.  Equality with the ground-state side is a theorem
    (`relaxations_eq`) that uses the equal-curvature assumption, not a
    definition. -/
def reorganizationEnergy (lam e00 : ℝ) : ℝ :=
  excitedRelaxation lam e00

end StokesShift


/-! ### Source module `Statements.lean` (verbatim body) / 源模块 `Statements.lean`（逐字正文） -/


/-
  Stokes Shift (TH-000039) — proposition-level statements.

  The abbreviations below package the Theory Card's claims in Prop form so that
  they can be consumed by later relation analysis without unfolding the model.
  All proofs live in `Proofs.lean`; nothing here is axiomatic.
-/

namespace StokesShift

/-- First card claim: for two equal-curvature harmonic surfaces the Stokes
    shift equals $2\lambda$, for every value of the zero–zero energy. -/
abbrev ShiftEqualsTwoLambdaStatement : Prop :=
  ∀ (lam e00 : ℝ), stokesShift lam e00 = 2 * lam

/-- Second card claim (independence of the zero–zero energy): the shift is the
    same for any two values of `e00` at fixed curvature. -/
abbrev ShiftIndependentOfZeroZeroStatement : Prop :=
  ∀ (lam e00₁ e00₂ : ℝ), stokesShift lam e00₁ = stokesShift lam e00₂

/-- Third card claim: the shift equals twice the reorganisation energy of the
    declared model. -/
abbrev TwiceReorganizationStatement : Prop :=
  ∀ (lam e00 : ℝ), stokesShift lam e00 = 2 * reorganizationEnergy lam e00

/-- Positivity of the shift under the card's hypothesis `λ > 0`; this makes the
    card's hypotheses load-bearing in the main statement. -/
abbrev ShiftPositivityStatement : Prop :=
  ∀ (lam e00 : ℝ), 0 < lam → 0 < stokesShift lam e00

/-- **Card-level statement**: conjunction of the three algebraic claims and
    the strict positivity consequence, all under the explicit card hypothesis
    `0 < lam`.  Proved as `StokesShift.stokes_shift_theorem`. -/
abbrev StokesShiftStatement : Prop :=
  ∀ (lam e00 : ℝ), 0 < lam →
    stokesShift lam e00 = 2 * lam ∧
    (∀ e00' : ℝ, stokesShift lam e00' = stokesShift lam e00) ∧
    stokesShift lam e00 = 2 * reorganizationEnergy lam e00 ∧
    0 < stokesShift lam e00

/-- Interface statement for the general offset-invariance lemma: adding a
    constant to the upper surface of an arbitrary two-surface model leaves the
    two-point shift unchanged. -/
abbrev OffsetInvarianceStatement : Prop :=
  ∀ (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ),
    genericShift S0 (fun q => S1 q + c) qAbs qEm = genericShift S0 S1 qAbs qEm

end StokesShift


/-! ### Source module `Proofs.lean` (verbatim body) / 源模块 `Proofs.lean`（逐字正文） -/


/-
  Stokes Shift (TH-000039) — proofs.

  Main declaration: `StokesShift.stokes_shift_theorem`.

  Proof structure (closed proofs only; no placeholder steps, no project-specific
  axiomatic declarations, no opaque evaluation shortcuts):
    1. `genericShift_offset_invariant` — for ARBITRARY surfaces, adding a
       constant to the upper surface leaves the two-point shift unchanged.
    2. `excitedSurface_offset` — the card's `e00` is exactly such a constant
       offset, by function extensionality and ring algebra.
    3. Independence of `e00` follows from (1)+(2), not from unfolding the
       quadratic model.
    4. The algebraic evaluations of absorption / emission / zero–zero energies,
       the two relaxation energies and their sum give `2λ` and
       `2 * reorganizationEnergy`.
    5. `λ > 0` is used by `linarith` to obtain strict positivity.
    6. Nontriviality witnesses show the shift is nonzero, the model parameters
       are inhabited, and absolute emission energies do vary with `e00` while
       the shift does not.
-/

namespace StokesShift

/-! ### General offset invariance (relation-analysis interface) -/

/-- For arbitrary ground and excited surfaces, shifting the upper surface by a
    constant `c` does not change the difference of the two vertical gaps.  This
    is a statement about functions, not a definitional unfolding of the
    quadratic model. -/
theorem genericShift_offset_invariant (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ) :
    genericShift S0 (fun q => S1 q + c) qAbs qEm = genericShift S0 S1 qAbs qEm := by
  simp only [genericShift, verticalGap]
  ring

/-- The card's zero–zero energy `e00` enters the excited surface as an additive
    constant: changing it from `e00₁` to `e00₂` is a constant offset. -/
theorem excitedSurface_offset (lam e00₁ e00₂ : ℝ) :
    excitedSurface lam e00₂ = fun q => excitedSurface lam e00₁ q + (e00₂ - e00₁) := by
  funext q
  simp only [excitedSurface]
  ring

/-! ### Evaluations of the declared model -/

/-- $E_{abs}=\lambda+e_{00}$. -/
theorem absorptionEnergy_eq (lam e00 : ℝ) :
    absorptionEnergy lam e00 = lam + e00 := by
  simp only [absorptionEnergy, verticalGap, excitedSurface, groundSurface]
  ring

/-- $E_{em}=e_{00}-\lambda$. -/
theorem emissionEnergy_eq (lam e00 : ℝ) :
    emissionEnergy lam e00 = e00 - lam := by
  simp only [emissionEnergy, verticalGap, excitedSurface, groundSurface]
  ring

/-- In the declared normalisation the gap between the two minima is exactly the
    card's parameter `e00`; this justifies reading `e00` as the 0–0 energy. -/
theorem zeroZeroEnergy_eq_e00 (lam e00 : ℝ) :
    zeroZeroEnergy lam e00 = e00 := by
  simp only [zeroZeroEnergy, excitedSurface, groundSurface]
  ring

/-- The Stokes shift is the difference of absorption and emission energies, as
    stated on the card. -/
theorem stokesShift_eq_abs_sub_em (lam e00 : ℝ) :
    stokesShift lam e00 = absorptionEnergy lam e00 - emissionEnergy lam e00 := by
  rfl

/-- Excited-state relaxation energy of the equal-curvature model. -/
theorem excitedRelaxation_eq_lam (lam e00 : ℝ) :
    excitedRelaxation lam e00 = lam := by
  unfold excitedRelaxation
  rw [absorptionEnergy_eq, zeroZeroEnergy_eq_e00]
  ring

/-- Ground-state relaxation energy of the equal-curvature model. -/
theorem groundRelaxation_eq_lam (lam e00 : ℝ) :
    groundRelaxation lam e00 = lam := by
  unfold groundRelaxation
  rw [emissionEnergy_eq, zeroZeroEnergy_eq_e00]
  ring

/-- Equal force constants make the two relaxation energies equal.  This is the
    step that turns "twice the relaxation energy" into "twice λ". -/
theorem relaxations_eq (lam e00 : ℝ) :
    excitedRelaxation lam e00 = groundRelaxation lam e00 := by
  rw [excitedRelaxation_eq_lam, groundRelaxation_eq_lam]

/-- The shift splits into the two relaxation contributions. -/
theorem stokesShift_eq_relaxation_sum (lam e00 : ℝ) :
    stokesShift lam e00 = excitedRelaxation lam e00 + groundRelaxation lam e00 := by
  rw [stokesShift_eq_abs_sub_em]
  unfold excitedRelaxation groundRelaxation
  ring

/-! ### Main results -/

/-- **Independence of the 0–0 energy.**  Derived from the general offset
    invariance theorem, not from expanding the quadratics. -/
theorem stokes_shift_independent_of_e00 (lam e00₁ e00₂ : ℝ) :
    stokesShift lam e00₁ = stokesShift lam e00₂ := by
  have h := genericShift_offset_invariant (groundSurface lam) (excitedSurface lam e00₁)
    (e00₂ - e00₁) 0 1
  have hfun := excitedSurface_offset lam e00₁ e00₂
  unfold stokesShift
  rw [hfun]
  exact h.symm

/-- **Stokes shift equals `2λ`**, independent of `e00`. -/
theorem stokes_shift_eq_two_lambda (lam e00 : ℝ) :
    stokesShift lam e00 = 2 * lam := by
  rw [stokesShift_eq_abs_sub_em, absorptionEnergy_eq, emissionEnergy_eq]
  ring

/-- **Stokes shift equals twice the reorganisation energy** of the declared
    model (card's "equals twice the reorganization energy"). -/
theorem stokes_shift_eq_twice_reorganization_energy (lam e00 : ℝ) :
    stokesShift lam e00 = 2 * reorganizationEnergy lam e00 := by
  simpa [reorganizationEnergy, excitedRelaxation_eq_lam] using
    (stokes_shift_eq_two_lambda lam e00)

/-- Under the card's `λ > 0` the shift is strictly positive: absorption lies
    above emission. -/
theorem stokes_shift_pos (lam e00 : ℝ) (hlam : 0 < lam) :
    0 < stokesShift lam e00 := by
  rw [stokes_shift_eq_two_lambda]
  linarith

/-- **Primary declaration.**  Card-level statement, proved by combining the
    offset-invariance lemma, the model evaluations, the relaxation split and
    the strict-positivity consequence of `0 < lam`. -/
theorem stokes_shift_theorem : StokesShiftStatement := by
  intro lam e00 hlam
  constructor
  · exact stokes_shift_eq_two_lambda lam e00
  constructor
  · intro e00'
    exact stokes_shift_independent_of_e00 lam e00' e00
  constructor
  · exact stokes_shift_eq_twice_reorganization_energy lam e00
  · exact stokes_shift_pos lam e00 hlam

/-! ### Proposition-level statements for the relation interface -/

theorem offsetInvarianceStatement : OffsetInvarianceStatement := by
  intro S0 S1 c qAbs qEm
  exact genericShift_offset_invariant S0 S1 c qAbs qEm

theorem shiftEqualsTwoLambdaStatement : ShiftEqualsTwoLambdaStatement := by
  intro lam e00
  exact stokes_shift_eq_two_lambda lam e00

theorem shiftIndependentOfZeroZeroStatement : ShiftIndependentOfZeroZeroStatement := by
  intro lam e00₁ e00₂
  exact stokes_shift_independent_of_e00 lam e00₁ e00₂

theorem twiceReorganizationStatement : TwiceReorganizationStatement := by
  intro lam e00
  exact stokes_shift_eq_twice_reorganization_energy lam e00

theorem shiftPositivityStatement : ShiftPositivityStatement := by
  intro lam e00 hlam
  exact stokes_shift_pos lam e00 hlam

/-! ### Nontriviality / non-vacuity witnesses -/

/-- Concrete numerical instance of the declared model: at `λ=1`, `e00=0` the
    absorption energy is `1`, the emission energy is `-1`, the 0–0 energy is
    `0`, and the Stokes shift is `2`.  The model is inhabited and the shift is
    not identically zero. -/
theorem witness_numeric :
    stokesShift 1 0 = 2 ∧ absorptionEnergy 1 0 = 1 ∧
      emissionEnergy 1 0 = -1 ∧ zeroZeroEnergy 1 0 = 0 := by
  constructor
  · rw [stokes_shift_eq_two_lambda]; norm_num
  constructor
  · rw [absorptionEnergy_eq]; norm_num
  constructor
  · rw [emissionEnergy_eq]; norm_num
  · simpa using (zeroZeroEnergy_eq_e00 1 0)

/-- The shift is strictly positive in a concrete instance. -/
theorem witness_shift_pos : 0 < stokesShift 1 0 := by
  rw [stokes_shift_eq_two_lambda]
  norm_num

/-- Nontriviality of the independence claim: two different 0–0 energies give
    different ABSOLUTE emission energies (so the card's disclaimer about not
    predicting the absolute emission energy is respected) while the Stokes
    shift is unchanged. -/
theorem emission_varies_but_shift_constant :
    ∃ e00₁ e00₂ : ℝ, e00₁ ≠ e00₂ ∧
      emissionEnergy 1 e00₁ ≠ emissionEnergy 1 e00₂ ∧
      stokesShift 1 e00₁ = stokesShift 1 e00₂ := by
  refine ⟨0, 1, ?_, ?_, ?_⟩
  · norm_num
  · norm_num [emissionEnergy_eq]
  · exact stokes_shift_independent_of_e00 1 0 1

end StokesShift
