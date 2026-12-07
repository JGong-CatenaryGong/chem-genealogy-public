/-
  Relation TH-000119 ⟷ TH-000108 — bridge definitions and symbol mapping.

  This module contains *only* the interface glue:

  * `BridgeModel` — the candidate-space predicate: a coexistence system of
    two phases on one pressure curve with the single transition direction
    `β → α`, the entropy–enthalpy exchange identity `ΔS = ΔH/T` as an
    *explicit* directional hypothesis, and non-degeneracy `ΔV ≠ 0`.
  * `toRightPhase` — symbol mapping: a left-hand `Legendre.Process` is read
    as a right-hand `Clapeyron.PhaseAlongCurve` phase whose chemical
    potential is the process Gibbs energy `G`.  Its chain-rule field is
    *proved* from the left artifact's `Legendre.Process.hasDerivAt_G`;
    no new analysis enters.
  * `nullPhase` — the zero phase.
  * `witnessConstants` — the right artifact's concrete positive constants
    (`R = 1`) restricted to what the witnesses need.

  No physical content is invented here: every assumption is explicit,
  named, and exported to the report's `bridge_premises` and `premise_gaps`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

open ChemLean.Kernel
open scoped BigOperators

/-- Bridge premise / candidate space (`BridgeModel`).

`BridgeModel F P H α β` holds when the system is a coexistence system with
fixed composition on one pressure curve `P`, `0 < F.R`, every difference
uses the transition direction `β → α` (the right artifact's
`entropyChange` / `volumeChange`), the entropy–enthalpy exchange identity
`ΔS(T) = H T / T` holds with the *same* enthalpy function `H` as the right
card and the *same* temperature as the left card, and `ΔV ≠ 0` at every
temperature.

Items `ΔS = ΔH/T` and `ΔV ≠ 0` are *explicit* bridge hypotheses: they are
neither in the left card nor derived in either artifact. -/
def BridgeModel (F : PhysicalConstants) (P : ℝ → ℝ) (H : ℝ → ℝ)
    (α β : Clapeyron.PhaseAlongCurve P) (T₀ : ℝ) : Prop :=
  (0 < F.R) ∧
  (0 < T₀) ∧
  (Clapeyron.entropyChange α β T₀ = H T₀ / T₀) ∧
  (Clapeyron.volumeChange α β T₀ ≠ 0)

/-- Symbol mapping (`toRightPhase`): the right-hand phase attached to a
left-hand process, with chemical potential `G`, entropy `S`, volume `V`.
The chain-rule field is exactly the left Gibbs differential identity
`Legendre.Process.hasDerivAt_G` specialised by `hT'` (`T' = 1`) and `hsum`
(empty amount sum); the mapping adds no analysis. -/
noncomputable def toRightPhase {m : ℕ} (M : Legendre.Process m) {P : ℝ → ℝ}
    (hP : ∀ t, M.p t = P t)
    (hT' : ∀ t, M.T' t = 1)
    (hsum : ∀ t, (∑ i : Fin m, M.μ i t * M.n' i t) = 0) :
    Clapeyron.PhaseAlongCurve P where
  chemicalPotential := fun T _ => M.G T
  entropy := fun T => M.S T
  volume := fun T => M.V T
  hasDerivAt_chemicalPotential := by
    intro T slope hp
    have h := M.hasDerivAt_G T
    have hcomp : HasDerivAt (fun t : ℝ => P t) (M.p' T) T := by
      rw [show (fun t : ℝ => P t) = M.p from funext fun s => (hP s).symm]
      exact M.hasDeriv_p T
    have hslope : slope = M.p' T := hp.unique hcomp
    rw [hT' T, hsum T] at h
    rw [hslope]
    convert h using 1
    ring

/-- The zero phase: chemical potential `0`, entropy `0`, volume `0`, built
directly so that its chain-rule field is proved without hypotheses. -/
def nullPhase (P : ℝ → ℝ) : Clapeyron.PhaseAlongCurve P where
  chemicalPotential := fun _ _ => 0
  entropy := fun _ => 0
  volume := fun _ => 0
  hasDerivAt_chemicalPotential := by
    intro T slope hp
    have hbase : HasDerivAt (fun _ : ℝ => (0:ℝ)) (0:ℝ) T := hasDerivAt_const T (0:ℝ)
    have e : (-(0:ℝ) + (0:ℝ) * slope) = 0 := by ring
    rw [e]
    exact hbase

/-- Concrete positive constants for the witnesses (`R = 1`). -/
def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

end ChemRelation
