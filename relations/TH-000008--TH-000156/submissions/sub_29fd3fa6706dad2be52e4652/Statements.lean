/-
ChemLean relation package — Statements layer.

Main declaration `ChemRelation.Result`, the exclusion (separation) lemma, the
concrete witnesses, and their proofs.

The relation established here is a *conditional composition*: under the explicit
bridge hypothesis `SameKernelHbar` (both artifacts calibrate `ℏ` from the same
shared kernel `PhysicalConstants`), the Landau–Zener probability law can be
rewritten in the shared `h` convention and the CCR Heisenberg bound is the same
action quantity `h / (4π) > 0`.  The relation is *not* a physical implication
between the Landau–Zener transition law and the Heisenberg inequality; the
separation lemma below shows that the shared CCR datum `ℏ` does not determine the
Landau–Zener survival probability.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel

/-! ## 1. Left endpoint in the shared `h` convention -/

/-- The Landau–Zener exponent written through the kernel Planck constant `h`,
under the explicit bridge hypothesis `M.hbar = LZ.hbarOf C`. -/
theorem lz_exponent_via_ccr_hbar (M : LZ.LandauZenerModel) (C : PhysicalConstants)
    (h : SameKernelHbar M C) :
    M.exponent = 4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|) :=
  LZ.exponent_eq_h_convention M C h

/-- The card's Landau–Zener law and its probability content, re-expressed through
the shared kernel constant and combined with the CCR calibration hypothesis. -/
theorem lz_survival_at_ccr_hbar (M : LZ.LandauZenerModel) (C : PhysicalConstants)
    (h : SameKernelHbar M C) :
    M.exponent = 4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|) ∧
    M.diabaticSurvival
        = Real.exp (-(4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|))) ∧
    0 < M.diabaticSurvival ∧ M.diabaticSurvival ≤ 1 ∧
    M.diabaticSurvival + M.adiabaticSurvival = 1 := by
  obtain ⟨h1, _, hsum, hpos, hle, _, _, _⟩ := LZ.landauZener_transition M
  refine ⟨lz_exponent_via_ccr_hbar M C h, ?_, hpos, hle, hsum⟩
  rw [h1]
  rw [show 2 * Real.pi * M.V ^ 2 / (M.hbar * |M.α|) = M.exponent from rfl,
    lz_exponent_via_ccr_hbar M C h]

/-! ## 2. Right endpoint in the shared `h` convention -/

/-- The CCR Heisenberg bound `ℏ/2` equals `h / (4π)` when `ℏ` is the kernel
reduced constant `CCR.hbar C`. -/
theorem ccr_heisenberg_bound_at_kernel_hbar (C : PhysicalConstants) :
    (CCR.hbar C).val / 2 = C.h / (4 * Real.pi) := by
  rw [CCR.hbar_val]
  have h2 : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
  have h4 : (4 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The shared Heisenberg bound is strictly positive (this is where the two
artifacts' positivity premises meet). -/
theorem ccr_heisenberg_bound_pos (C : PhysicalConstants) :
    0 < (CCR.hbar C).val / 2 := by
  have h := CCR.hbar_pos C
  linarith

/-! ## 3. Separation: `ℏ` alone does not determine the Landau–Zener survival law -/

/-- The Landau–Zener model calibrated to the kernel constant `C` but with the
coupling switched off (`V = 0`, hence `P_dia = 1`). -/
noncomputable def zeroCouplingKernelModel (C : PhysicalConstants) : LZ.LandauZenerModel :=
  { V := 0, α := 1, hbar := LZ.hbarOf C
    α_ne := by norm_num, hbar_pos := LZ.hbarOf_pos C }

theorem zeroCouplingKernelModel_hbar (C : PhysicalConstants) :
    (zeroCouplingKernelModel C).hbar = LZ.hbarOf C := rfl

theorem zeroCouplingKernelModel_survival (C : PhysicalConstants) :
    (zeroCouplingKernelModel C).diabaticSurvival = 1 := by
  apply (LZ.diabaticSurvival_eq_one_iff _).mpr
  rfl

/-- A concrete left endpoint calibrated to `C = LZ.unitConstants` with a
nonvanishing coupling; its survival probability is strictly below `1`. -/
theorem hbarModel_survival_lt_one :
    LZ.hbarModel.diabaticSurvival < 1 := by
  have hV : LZ.hbarModel.V ≠ 0 := by
    rw [show LZ.hbarModel.V = 1 from rfl]
    norm_num
  obtain ⟨_, _, _, _, _, _, _, hstrict⟩ := LZ.landauZener_transition LZ.hbarModel
  exact (hstrict hV).1

/-- **Exclusion / separation lemma.** Two Landau–Zener models with the same `ℏ`
(hence the same CCR datum) but different survival probabilities exist.  Thus the
right endpoint's data do not determine the left endpoint's prediction, and the
two artifacts are not observationally equivalent in the candidate space. -/
theorem separation_under_shared_hbar :
    ∃ M N : LZ.LandauZenerModel,
      M.hbar = N.hbar ∧ M.diabaticSurvival ≠ N.diabaticSurvival := by
  refine ⟨zeroCouplingKernelModel LZ.unitConstants, LZ.hbarModel, rfl, ?_⟩
  rw [zeroCouplingKernelModel_survival]
  intro h
  have h' : LZ.hbarModel.diabaticSurvival = 1 := h.symm
  have hlt := hbarModel_survival_lt_one
  rw [h'] at hlt
  exact lt_irrefl 1 hlt

/-! ## 4. Concrete witnesses for both endpoints -/

/-- A nonempty concrete witness touching both endpoints: the left model carries
the kernel reduced constant, its exponent is the closed form `4π²` in natural
units, and the right Heisenberg bound for the same kernel constant is positive. -/
theorem witness_both_endpoints :
    LZ.hbarModel.hbar = LZ.hbarOf LZ.unitConstants ∧
    LZ.hbarModel.exponent = 4 * Real.pi ^ 2 ∧
    LZ.hbarOf LZ.unitConstants = (CCR.hbar LZ.unitConstants).val ∧
    0 < (CCR.hbar LZ.unitConstants).val / 2 :=
  ⟨rfl, LZ.hbarModel_exponent, shared_hbar LZ.unitConstants,
    ccr_heisenberg_bound_pos LZ.unitConstants⟩

/-- The two survival probabilities of the witness are ordered as the left
artifact predicts (`V = 0` gives `1`, `V = 1` gives `< 1`). -/
theorem witness_survival_order :
    (zeroCouplingKernelModel LZ.unitConstants).diabaticSurvival = 1 ∧
    LZ.hbarModel.diabaticSurvival < 1 :=
  ⟨zeroCouplingKernelModel_survival LZ.unitConstants, hbarModel_survival_lt_one⟩

/-! ## 5. Main relation declaration -/

/-- **Main relation result.** Under the explicit bridge hypothesis that both
artifacts calibrate `ℏ` from the same kernel `PhysicalConstants`:

1. the Landau–Zener exponent and survival probabilities take the shared-`h`
   form `4π²V²/(h|α|)`, with the probability bounds of the left artifact;
2. the CCR Heisenberg bound is `h/(4π) > 0`;
3. `ℏ` alone is not enough to determine the Landau–Zener survival probability
   (separation), so the composition is not an observational equivalence.

This is a `conditionalComposition`: it composes the explicit premises of the two
accepted artifacts at their only shared interface (the kernel-calibrated
`ℏ` with dimension action), and makes no claim of physical implication between
the Landau–Zener asymptotic law and the Heisenberg inequality. -/
theorem Result :
    (∀ (M : LZ.LandauZenerModel) (C : PhysicalConstants), SameKernelHbar M C →
      M.exponent = 4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|) ∧
      M.diabaticSurvival
        = Real.exp (-(4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|))) ∧
      0 < M.diabaticSurvival ∧ M.diabaticSurvival ≤ 1 ∧
      M.diabaticSurvival + M.adiabaticSurvival = 1) ∧
    (∀ C : PhysicalConstants,
      (CCR.hbar C).val / 2 = C.h / (4 * Real.pi) ∧
      0 < (CCR.hbar C).val / 2) ∧
    (∃ M N : LZ.LandauZenerModel,
      M.hbar = N.hbar ∧ M.diabaticSurvival ≠ N.diabaticSurvival) := by
  refine ⟨?_, ?_, separation_under_shared_hbar⟩
  · intro M C h
    obtain ⟨hExp, hSurv, hPos, hLe, hSum⟩ := lz_survival_at_ccr_hbar M C h
    exact ⟨hExp, hSurv, hPos, hLe, hSum⟩
  · intro C
    exact ⟨ccr_heisenberg_bound_at_kernel_hbar C, ccr_heisenberg_bound_pos C⟩

end ChemRelation
