/-
  TH-000049 — Variational Theorem.

  Definitions follow the Theory Card literally:
    E_φ = ⟨φ|Ĥ|φ⟩ = ∫ φ* Ĥ φ dτ,
    φ   = ∑_n c_n ψ_n   (expansion in the complete eigenfunction set of Ĥ),
    E_φ = ∑_n |c_n|² E_n,   ∑_n |c_n|² = 1  (normalised trial function),
    E_φ ≥ E_0,  with equality iff φ is the exact ground-state eigenfunction.

  The shared kernel interface `ChemLean.Kernel.VariationalInterface` (energy
  ladder bounded below by `E_0`, trial-state type, `energyExpectation`,
  `normalized`, `wellBehaved`) is reused, not redefined.  What the kernel does
  not carry is the eigenfunction expansion of the trial state; that is supplied
  here as an explicit structure `ExpansionModel` whose every field is an
  explicit premise (reported in `report.json.premise_gaps`).

  No measure theory, no operator theory, no boundary-condition analysis is
  hidden: the boundary conditions / admissibility of the trial function enter
  only through the kernel predicates `normalized` and `wellBehaved`, exactly as
  the card words them ("normalized, well-behaved trial function satisfying the
  boundary conditions of the problem").
-/
import ChemLean.Kernel.Spectral
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace VAR

open ChemLean.Kernel

/-- An **admissible** trial state: normalised and well-behaved (the card's
"normalized, well-behaved trial function satisfying the boundary conditions of
the problem").  This is only a conjunction of the two kernel predicates
`normalized` and `wellBehaved` of `ChemLean.Kernel.VariationalInterface`. -/
def Admissible {State : Type*} (V : VariationalInterface State) (φ : State) : Prop :=
  V.normalized φ ∧ V.wellBehaved φ

theorem admissible_iff {State : Type*} (V : VariationalInterface State) (φ : State) :
    Admissible V φ ↔ V.normalized φ ∧ V.wellBehaved φ :=
  Iff.rfl

/-- A variational model in which every admissible trial state is expanded in
the complete eigenfunction set of `Ĥ`.

Fields (all explicit premises, no hidden physics):
* `coeff φ n` — the expansion coefficient `c_n` of `φ` on the `n`-th exact
  eigenfunction `ψ_n`; the `n`-th exact energy is `energy n`.
* `norm_hasSum` — normalisation `∑_n |c_n|² = 1` for admissible `φ`.
* `expectation_eq` — the card's identity `E_φ = ∑_n |c_n|² E_n`.
* `expectation_summable` — the variational integral exists (convergence of the
  expansion of `⟨φ|Ĥ|φ⟩`).
* `IsEigenstate φ n` — `φ` is the exact `n`-th eigenfunction.
* `eigenstate_support` — an exact eigenfunction is supported on a single level.
* `eigenstate_of_ground_support` — a state supported on level `0` only is the
  exact ground-state eigenfunction (used only for the non-degenerate reading of
  the card's "if and only if"). -/
structure ExpansionModel (State : Type*) extends VariationalInterface State where
  coeff : State → ℕ → ℂ
  norm_hasSum : ∀ φ : State, normalized φ ∧ wellBehaved φ →
    HasSum (fun n => Complex.normSq (coeff φ n)) 1
  expectation_eq : ∀ φ : State, normalized φ ∧ wellBehaved φ →
    energyExpectation φ = ∑' n, Complex.normSq (coeff φ n) * energy n
  expectation_summable : ∀ φ : State, normalized φ ∧ wellBehaved φ →
    Summable (fun n => Complex.normSq (coeff φ n) * energy n)
  IsEigenstate : State → ℕ → Prop
  eigenstate_support : ∀ (φ : State) (n : ℕ), IsEigenstate φ n →
    ∀ m : ℕ, Complex.normSq (coeff φ m) ≠ 0 → m = n
  eigenstate_of_ground_support : ∀ φ : State,
    (∀ m : ℕ, Complex.normSq (coeff φ m) ≠ 0 → m = 0) → IsEigenstate φ 0

namespace ExpansionModel

/-- `φ` is an admissible trial state of `M` (normalised and well-behaved). -/
def Admissible {State : Type*} (M : ExpansionModel State) (φ : State) : Prop :=
  M.normalized φ ∧ M.wellBehaved φ

theorem admissible_iff {State : Type*} (M : ExpansionModel State) (φ : State) :
    M.Admissible φ ↔ M.normalized φ ∧ M.wellBehaved φ :=
  Iff.rfl

/-- The occupation weight `|c_n|²` of level `n` in the trial state `φ`. -/
noncomputable def weight {State : Type*} (M : ExpansionModel State) (φ : State) (n : ℕ) : ℝ :=
  Complex.normSq (M.coeff φ n)

theorem weight_nonneg {State : Type*} (M : ExpansionModel State) (φ : State) (n : ℕ) :
    0 ≤ M.weight φ n :=
  Complex.normSq_nonneg (M.coeff φ n)

/-- `φ` lies in the ground-state eigenspace: every level it occupies is
degenerate with the ground level (`E_n = E_0`). -/
def InGroundEigenspace {State : Type*} (M : ExpansionModel State) (φ : State) : Prop :=
  ∀ n : ℕ, M.weight φ n ≠ 0 → M.isGroundLevel n

/-- `φ` is an exact ground-state eigenfunction: it is the exact `n`-th
eigenfunction for some level degenerate with the ground level. -/
def IsGroundEigenstate {State : Type*} (M : ExpansionModel State) (φ : State) : Prop :=
  ∃ n : ℕ, M.IsEigenstate φ n ∧ M.isGroundLevel n

/-- The ground level is non-degenerate: every other level lies strictly above
`E_0`. -/
def NonDegenerateGround {State : Type*} (M : ExpansionModel State) : Prop :=
  ∀ n : ℕ, n ≠ 0 → M.energy 0 < M.energy n

end ExpansionModel

end VAR
