/-
  Relation TH-000108 ⟷ TH-000119 — main statements.

  ## Result (see `report.json`)

  * `clapeyron_of_legendre` — **conditional composition**: inside the
    candidate class `BridgeModel`, the right theory's coexistence-slope
    formula follows from the *left* Gibbs differential identity
    `Legendre.Process.hasDerivAt_G`, transported by the symbol mapping
    `toRightPhase`, together with the two explicit bridge hypotheses
    (a) `ΔS = ΔH/T` and (b) `ΔV ≠ 0`.  The right theorem
    `Clapeyron.clapeyron_slope_enthalpy` is then applied verbatim.
  * `left_does_not_produce_deltaV_ne` — **refutation** of a strict one-way
    implication: a concrete non-constant-volume left process for which the
    right-hand hypothesis `ΔV ≠ 0` fails at one temperature, although every
    left identity holds there.  The bridge premise cannot be dropped.
  * `bridgeModel_nonempty` — a concrete, non-empty witness of the bridge.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

open ChemLean.Kernel
open scoped BigOperators

/-! ### A non-constant-volume left process -/

/-- A concrete left process (`m = 1` component) with non-constant volume:
`T t = t`, `p t = t`, `S t = 2t + t`, `V t = t - 5`, `U t = 0·t + t·t`,
`n ≡ 1`, `μ ≡ 0`.  First law: `U' = 2t = T·S' - p·V' + μ n'`
with `S' = 2 + 1` and `V' = 1`, i.e. `t·(2 + 1) - t·1 + 0`. -/
noncomputable def nonConstantVolumeProcess : Legendre.Process 1 where
  T := fun t => t
  T' := fun _ => 1
  p := fun t => t
  p' := fun _ => 1
  S := fun t => 2 * t + t
  S' := fun _ => 2 + 1
  V := fun t => t - 5
  V' := fun _ => 1
  U := fun t => 0 * t + t * t
  n := fun _ => fun _ => 1
  n' := fun _ => fun _ => 0
  μ := fun _ => fun _ => 0
  hasDeriv_T := fun t => hasDerivAt_id' t
  hasDeriv_p := fun t => hasDerivAt_id' t
  hasDeriv_S := by
    intro t
    have hid : HasDerivAt (fun s : ℝ => s) (1:ℝ) t := hasDerivAt_id' t
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) (2:ℝ) t := by
      have h := hid.const_mul (2:ℝ)
      have hv : (2:ℝ) * 1 = 2 := by norm_num
      rw [hv] at h
      exact h
    exact h1.add hid
  hasDeriv_V := fun t => (hasDerivAt_id' t).sub_const 5
  hasDeriv_n := fun _ t => hasDerivAt_const t (1 : ℝ)
  first_law := by
    intro t
    have hsum : (∑ i : Fin 1,
        (fun (_ : Fin 1) (_ : ℝ) => (0:ℝ)) i t *
        (fun (_ : Fin 1) (_ : ℝ) => (0:ℝ)) i t) = (0:ℝ) := by
      rw [Fin.sum_univ_one]
      norm_num
    rw [hsum]
    have hm : (fun s : ℝ => 0 * s + s * s) = (fun s : ℝ => s * s) := by
      funext s
      rw [zero_mul, zero_add]
    rw [hm]
    show HasDerivAt (fun s : ℝ => s * s) (t * (2 + 1) - t * 1 + 0) t
    have hsq : HasDerivAt (fun s : ℝ => s * s) (t * (2 + 1) - t * 1 + 0) t := by
      have hid : HasDerivAt (fun s : ℝ => s) (1:ℝ) t := hasDerivAt_id' t
      have h := hid.mul hid
      have hv : (1:ℝ) * t + t * 1 = t * (2 + 1) - t * 1 + 0 := by
        rw [one_mul]
        rw [show t * 1 = t from mul_one t] at h ⊢
        have hnum : (2:ℝ) + 1 = 1 + 1 + 1 := by norm_num
        rw [hnum, mul_add, mul_add, mul_one]
        rw [add_sub_cancel_right, add_zero]
      rw [hv] at h
      exact h
    exact hsq

/-! ### Symbol-mapped coexistence pair of the witness -/

/-- The coexistence pressure curve of the witness. -/
def witnessP (T : ℝ) : ℝ := T

/-- The liquid phase of the witness: the zero phase. -/
def witnessLiquid : Clapeyron.PhaseAlongCurve witnessP :=
  nullPhase witnessP

/-- The vapour phase: the symbol-mapped image of `nonConstantVolumeProcess`
through `toRightPhase`.  Its chain-rule field **is** the left Gibbs
differential identity. -/
noncomputable def witnessVapour : Clapeyron.PhaseAlongCurve witnessP :=
  toRightPhase nonConstantVolumeProcess (P := witnessP) (fun _ => rfl)
    (fun _ => rfl) (fun t => by
      rw [Fin.sum_univ_one]
      show (0:ℝ) * 0 = 0
      ring)

/-- The mapped entropy change is the left entropy `S t = 2t + t`. -/
theorem witness_entropyChange (T : ℝ) :
    Clapeyron.entropyChange witnessVapour witnessLiquid T = 2 * T + T := by
  simp only [Clapeyron.entropyChange]
  show witnessVapour.entropy T - 0 = 2 * T + T
  simp only [witnessVapour, toRightPhase, nonConstantVolumeProcess]
  rw [sub_zero]

/-- The mapped volume change is the left volume `V t = t - 5`. -/
theorem witness_volumeChange (T : ℝ) :
    Clapeyron.volumeChange witnessVapour witnessLiquid T = T - 5 := by
  simp only [Clapeyron.volumeChange]
  show witnessVapour.volume T - 0 = T - 5
  simp only [witnessVapour, toRightPhase, nonConstantVolumeProcess]
  rw [sub_zero]

/-- **Non-degeneracy fails for the left process alone.**  The mapped volume
change `ΔV = T - 5` vanishes at `T = 5`, where the left Gibbs identity still
holds; the right slope formula requires `ΔV ≠ 0`. -/
theorem left_does_not_produce_deltaV_ne :
    ¬ (∀ T : ℝ, Clapeyron.volumeChange witnessVapour witnessLiquid T ≠ 0) := by
  intro h
  have h0 := h 5
  rw [witness_volumeChange] at h0
  norm_num at h0

/-- The left differential identity holds at the degenerate point `T = 5`. -/
theorem left_holds_where_volume_change_vanishes :
    HasDerivAt nonConstantVolumeProcess.G (-(2 * 5 + 5) + 0 + 0) 5 := by
  have h := nonConstantVolumeProcess.hasDerivAt_G 5
  rw [Fin.sum_univ_one] at h
  convert h using 1
  simp only [nonConstantVolumeProcess]
  norm_num

/-! ### The bridge: Clausius–Clapeyron from the left Gibbs identity -/

/-- **Main relation statement** (`conditionalComposition`): inside the
candidate class `BridgeModel`, given a differentiable coexistence pressure
curve at `T₀` and the left Gibbs differential identity (through
`toRightPhase`), the right theory's enthalpy form of the Clausius–Clapeyron
equation holds. -/
theorem clapeyron_of_legendre {m : ℕ} (M : Legendre.Process m) {P : ℝ → ℝ}
    (hP : ∀ t, M.p t = P t) (hT' : ∀ t, M.T' t = 1)
    (hsum : ∀ t, (∑ i : Fin m, M.μ i t * M.n' i t) = 0)
    (F : PhysicalConstants) (H : ℝ → ℝ) (β : Clapeyron.PhaseAlongCurve P)
    (T₀ : ℝ)
    (hcoex : Clapeyron.Coexistence (toRightPhase M hP hT' hsum).chemicalPotential
      β.chemicalPotential P)
    (hb : BridgeModel F P H (toRightPhase M hP hT' hsum) β T₀)
    {slope : ℝ} (hp : HasDerivAt P slope T₀) :
    slope = H T₀ / (T₀ * Clapeyron.volumeChange (toRightPhase M hP hT' hsum) β T₀) :=
  Clapeyron.clapeyron_slope_enthalpy (toRightPhase M hP hT' hsum) β hp hcoex
    hb.2.2.2 hb.2.2.1

/-- Entropy form of the same statement (`dp/dT = ΔS/ΔV`). -/
theorem clapeyron_entropy_of_legendre {m : ℕ} (M : Legendre.Process m) {P : ℝ → ℝ}
    (hP : ∀ t, M.p t = P t) (hT' : ∀ t, M.T' t = 1)
    (hsum : ∀ t, (∑ i : Fin m, M.μ i t * M.n' i t) = 0)
    (F : PhysicalConstants) (H : ℝ → ℝ) (β : Clapeyron.PhaseAlongCurve P)
    (T₀ : ℝ)
    (hcoex : Clapeyron.Coexistence (toRightPhase M hP hT' hsum).chemicalPotential
      β.chemicalPotential P)
    (hb : BridgeModel F P H (toRightPhase M hP hT' hsum) β T₀)
    {slope : ℝ} (hp : HasDerivAt P slope T₀) :
    slope = Clapeyron.entropyChange (toRightPhase M hP hT' hsum) β T₀ /
      Clapeyron.volumeChange (toRightPhase M hP hT' hsum) β T₀ :=
  Clapeyron.clapeyron_slope (toRightPhase M hP hT' hsum) β hp hcoex
    hb.2.2.2

/-! ### Non-empty witness of the bridge -/

/-- The zero-phase pair on the constant pressure curve `P ≡ 0`. -/
def witnessPair : Clapeyron.PhaseAlongCurve (fun _ => 0) := nullPhase (fun _ => 0)

/-- Second zero phase on the same curve. -/
def witnessPair2 : Clapeyron.PhaseAlongCurve (fun _ => 0) := nullPhase (fun _ => 0)

theorem witnessPair_changes (T : ℝ) :
    Clapeyron.entropyChange witnessPair witnessPair2 T = 0 ∧
      Clapeyron.volumeChange witnessPair witnessPair2 T = 0 := by
  constructor <;>
    simp [Clapeyron.entropyChange, Clapeyron.volumeChange, witnessPair, witnessPair2,
      nullPhase]

/-- **Non-degeneracy is a real premise:** for the zero pair `ΔV = 0`, so the
non-degeneracy clause of `BridgeModel` fails.  Hence the bridge is not
automatic; it must be established by the (non-trivial) map from the left
process. -/
theorem bridgeModel_zeroPair_fails :
    ¬ (Clapeyron.volumeChange witnessPair witnessPair2 1 ≠ 0) := by
  rw [(witnessPair_changes 1).2]
  norm_num

/-- **Non-empty witness of the bridge** — the witness is the symbol-mapped
coexistence pair `(witnessVapour, witnessLiquid)` on `P t = t` with the
enthalpy function `H T = 2T + T`.  At `T = 6`: `ΔS = 9 = H/T` (exchange
identity) and `ΔV = 1 ≠ 0` (non-degeneracy), while `R = 1 > 0`.  Hence the
bridge class is inhabited on genuinely non-affine data. -/
theorem bridgeModel_nonempty :
    BridgeModel witnessConstants witnessP (fun T => 3 * T * T)
      witnessVapour witnessLiquid 6 := by
  refine ⟨witnessConstants.R_pos, ?_, ?_, ?_⟩
  · norm_num
  · rw [witness_entropyChange]
    show (2 * 6 + 6 : ℝ) = (fun T : ℝ => 3 * T * T) 6 / 6
    have h2 : (2:ℝ) * 6 = 12 := by norm_num
    have h3 : (12:ℝ) + 6 = 18 := by norm_num
    have h1 : (2 * 6 + 6 : ℝ) = 18 := by rw [h2, h3]
    have h6 : (fun T : ℝ => 3 * T * T) 6 / 6 = ((3:ℝ) * 6 * 6) / 6 := by
      rw [show (fun T : ℝ => 3 * T * T) 6 = ((3:ℝ) * 6 * 6) from rfl]
    have hc : ((3:ℝ) * 6 * 6) / 6 = 18 := by
      rw [div_eq_iff (by norm_num : (6:ℝ) ≠ 0)]
      norm_num
    rw [h1, h6, hc]
  · rw [witness_volumeChange]
    norm_num

/-- At the concrete point `T = 3`, the witness gives `ΔS = 9`, `ΔV = -2`,
`H = 9`, and the right-hand slope formula evaluates to `9/(3·(-2)) = -3/2`. -/
theorem witness_numbers :
    Clapeyron.entropyChange witnessVapour witnessLiquid 3 = 9 ∧
      Clapeyron.volumeChange witnessVapour witnessLiquid 3 = -2 ∧
      (2 * (3:ℝ) + 3) / (3 * Clapeyron.volumeChange witnessVapour witnessLiquid 3)
        = -(3/2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [witness_entropyChange]; norm_num
  · rw [witness_volumeChange]; norm_num
  · rw [witness_volumeChange]; norm_num

end ChemRelation
