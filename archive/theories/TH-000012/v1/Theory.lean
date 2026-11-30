/-
  M1 formal core for the overdamped Smoluchowski equation.

  This file records the probability current, the local zero-current
  equilibrium condition, the Einstein relation for D, and the distinction
  between flux-over-population and inverse-MFPT observables.  `V'` denotes
  `dV/dx`; the physical force is `-V'`.  The card
  `audit/theory-cards/Smoluchowski.json` carries the boundary conditions and
  the MFPT integral.

  The M1 additions are local and exact:

  * for `D != 0`, zero current is equivalent to the local detailed-balance
    relation `p' = -beta*V'*p` at each point;
  * the Einstein relation is stated as the exact product `D*(beta*m*gamma) = 1`;
  * absorbing, reflecting, and source/sink boundary data are separated as
    distinct conditions, and the unit-interval constant-current example is
    shown not to satisfy local detailed balance;
  * flux-over-population and inverse MFPT coincide exactly when `J*tau = n`.

  No MFPT quadrature, no global steady-state theorem, and no
  position-dependent-diffusion claim is made.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CompChemGenealogy.Theories.Smoluchowski

/-- The equilibrium candidate density `exp(-beta V(x))`. -/
noncomputable def stationaryDensity (beta : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(beta * V x))

theorem stationaryDensity_pos (beta : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    0 < stationaryDensity beta V x := Real.exp_pos _

/-- The one-dimensional Smoluchowski current in the convention
`partial_t p = -partial_x J` and `J = -D (p' + beta p V')`.
Here `V' = dV/dx`; the physical force is `-V'`. -/
noncomputable def current (D beta : ℝ) (V' p p' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D * (p' x + beta * p x * V' x)

/-- Local detailed balance `p' = -beta V' p` implies zero current. -/
theorem equilibrium_current_zero (D beta : ℝ) (V' p p' : ℝ → ℝ)
    (h : ∀ x, p' x = -beta * V' x * p x) :
    ∀ x, current D beta V' p p' x = 0 := by
  intro x
  unfold current
  rw [h x]
  ring

/-- For nonzero diffusion coefficient, zero current is exactly local
detailed balance at that point. -/
theorem current_eq_zero_iff (D beta : ℝ) (V' p p' : ℝ → ℝ) (hD : D ≠ 0)
    (x : ℝ) :
    current D beta V' p p' x = 0 ↔ p' x + beta * p x * V' x = 0 := by
  unfold current
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (neg_eq_zero.mp h') hD
    · exact h'
  · intro h
    rw [h]
    ring

/-- A stationary current field in the integrated (constant-current) sense; for
a differentiable current this is equivalent to `partial_t p = 0`. -/
def IsConstantCurrent (J : ℝ → ℝ) : Prop := ∀ x y, J x = J y

/-- Unit-interval source/sink balance for a declared steady state.  The
constant-current example is local; a normalized steady state requires the
domain, source, sink, and boundary data recorded in the card. -/
structure SteadySourceSink (flux source sink : ℝ) : Prop where
  source_eq : source = flux
  sink_eq : sink = flux

theorem unitIntervalSteadyStateWitness : SteadySourceSink 1 1 1 :=
  ⟨rfl, rfl⟩

/-- A nonzero source/sink balance forces a nonzero flux. -/
theorem steadySourceSink_flux_ne_zero {flux source sink : ℝ}
    (h : SteadySourceSink flux source sink) (hsource : source ≠ 0) : flux ≠ 0 := by
  intro hflux
  apply hsource
  rw [h.source_eq]
  exact hflux

theorem constantForceCurrentAtZero_eq_one :
    current 1 1 (fun _ => -1) (fun _ => 1) (fun _ => 0) 0 = 1 := by
  unfold current
  norm_num

/-- A nonzero constant current is possible: `p = 1`, `V' = -1`, `D = beta = 1`.
This is a local current-field statement, not an equilibrium state; the card
declares the unit interval, steady source/sink, and normalization. -/
theorem constantForceCurrent_stationary_nonzero :
    IsConstantCurrent (fun _ => 1) ∧
      current 1 1 (fun _ => -1) (fun _ => 1) (fun _ => 0) 0 ≠ 0 := by
  constructor
  · intro x y
    rfl
  · rw [constantForceCurrentAtZero_eq_one]
    norm_num

/-- The unit-interval constant-current example does not satisfy local detailed
balance: it is a nonequilibrium steady state with a declared source and sink,
not an equilibrium state. -/
theorem constantForceCurrent_not_equilibrium :
    ¬ (∀ x : ℝ, (fun _ => (0 : ℝ)) x =
      -1 * (fun _ => (-1 : ℝ)) x * (fun _ => (1 : ℝ)) x) := by
  intro h
  have h0 := h 0
  norm_num at h0

/-! ## Boundary distinctions

Absorbing (`tau = 0`), reflecting (`tau' = 0`), and source/sink data are kept
as separate conditions.  No MFPT quadrature is asserted here. -/

/-- Boundary kind for a one-dimensional exit problem. -/
inductive BoundaryKind where
  | absorbing
  | reflecting
  | sourceSink
  deriving DecidableEq, Repr

/-- Boundary data: the value and normal derivative at a declared boundary. -/
structure BoundaryData where
  value : ℝ
  derivative : ℝ
  kind : BoundaryKind

/-- The condition imposed by a boundary kind. -/
def BoundaryData.Satisfies (d : BoundaryData) : Prop :=
  match d.kind with
  | .absorbing => d.value = 0
  | .reflecting => d.derivative = 0
  | .sourceSink => True

theorem absorbing_satisfies_iff (value derivative : ℝ) :
    (BoundaryData.mk value derivative BoundaryKind.absorbing).Satisfies ↔
      value = 0 := Iff.rfl

theorem reflecting_satisfies_iff (value derivative : ℝ) :
    (BoundaryData.mk value derivative BoundaryKind.reflecting).Satisfies ↔
      derivative = 0 := Iff.rfl

theorem sourceSink_satisfies (value derivative : ℝ) :
    (BoundaryData.mk value derivative BoundaryKind.sourceSink).Satisfies := trivial

/-- Absorbing and reflecting conditions are logically independent: an
absorbing point need not have zero derivative. -/
theorem absorbing_not_reflecting :
    ∃ value derivative : ℝ,
      (BoundaryData.mk value derivative BoundaryKind.absorbing).Satisfies ∧
        ¬ (BoundaryData.mk value derivative BoundaryKind.reflecting).Satisfies := by
  refine ⟨0, 1, rfl, ?_⟩
  norm_num [BoundaryData.Satisfies]

/-- Reflecting and absorbing conditions are logically independent: a reflecting
point need not have zero value. -/
theorem reflecting_not_absorbing :
    ∃ value derivative : ℝ,
      (BoundaryData.mk value derivative BoundaryKind.reflecting).Satisfies ∧
        ¬ (BoundaryData.mk value derivative BoundaryKind.absorbing).Satisfies := by
  refine ⟨1, 0, rfl, ?_⟩
  norm_num [BoundaryData.Satisfies]

/-! ## Einstein relation -/

/-- `D = 1/(beta m gamma)`, which is `k_B T/(m gamma)` when
`beta = 1/(k_B T)`. -/
noncomputable def diffusionCoefficient (beta m gamma : ℝ) : ℝ :=
  1 / (beta * m * gamma)

theorem diffusionCoefficient_pos (beta m gamma : ℝ)
    (hbeta : 0 < beta) (hm : 0 < m) (hgamma : 0 < gamma) :
    0 < diffusionCoefficient beta m gamma := by
  unfold diffusionCoefficient
  exact div_pos one_pos (mul_pos (mul_pos hbeta hm) hgamma)

/-- Einstein relation in product form: `D*(beta*m*gamma) = 1`. -/
theorem diffusionCoefficient_mul (beta m gamma : ℝ)
    (hbeta : beta ≠ 0) (hm : m ≠ 0) (hgamma : gamma ≠ 0) :
    diffusionCoefficient beta m gamma * (beta * m * gamma) = 1 := by
  unfold diffusionCoefficient
  field_simp

theorem diffusionCoefficient_eq (kB T m gamma : ℝ)
    (hk : kB ≠ 0) (hT : T ≠ 0) (hm : m ≠ 0) (hg : gamma ≠ 0) :
    diffusionCoefficient (1 / (kB * T)) m gamma = kB * T / (m * gamma) := by
  unfold diffusionCoefficient
  field_simp [hk, hT, hm, hg]

/-! ## Flux versus inverse-MFPT observables -/

/-- The exit rate obtained by inverting a mean first-passage time. -/
noncomputable def exitRateFromMFPT (tau : ℝ) : ℝ := 1 / tau

/-- The flux-over-population rate in a steady state. -/
noncomputable def fluxOverPopulation (J n : ℝ) : ℝ := J / n

theorem exitRateFromMFPT_pos (tau : ℝ) (h : 0 < tau) : 0 < exitRateFromMFPT tau := by
  unfold exitRateFromMFPT
  exact one_div_pos.mpr h

theorem fluxOverPopulation_pos (J n : ℝ) (hJ : 0 < J) (hn : 0 < n) :
    0 < fluxOverPopulation J n := by
  unfold fluxOverPopulation
  exact div_pos hJ hn

/-- These two observables are not the same map: at `tau = 2`, `J = 1`,
`n = 10`, the first is `1/2` and the second is `1/10`. -/
theorem exitRate_ne_fluxOverPopulation :
    exitRateFromMFPT 2 ≠ fluxOverPopulation 1 10 := by
  unfold exitRateFromMFPT fluxOverPopulation
  norm_num

/-- Exact coincidence criterion: `J/n = 1/tau` exactly when `J*tau = n`. -/
theorem fluxOverPopulation_eq_exitRate_iff (J n tau : ℝ)
    (hn : n ≠ 0) (htau : tau ≠ 0) :
    fluxOverPopulation J n = exitRateFromMFPT tau ↔ J * tau = n := by
  unfold fluxOverPopulation exitRateFromMFPT
  rw [div_eq_div_iff hn htau]
  constructor <;> intro h <;> linarith

/-- The inverse-MFPT rate is strictly decreasing in the mean first-passage
time. -/
theorem exitRate_antitone (tau₁ tau₂ : ℝ) (h₁ : 0 < tau₁) (h : tau₁ < tau₂) :
    exitRateFromMFPT tau₂ < exitRateFromMFPT tau₁ := by
  unfold exitRateFromMFPT
  exact one_div_lt_one_div_of_lt h₁ h

end CompChemGenealogy.Theories.Smoluchowski
