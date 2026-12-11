/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), definitions.

  虚时基态投影：定义.

  The card evolves a state by

      ∂Ψ/∂τ = -(Ĥ - V_ref) Ψ

  and expands it in normalized eigenfunctions `Ĥ ψ_n = E_n ψ_n`, giving

      Ψ(τ) = ∑_n c_n e^{-(E_n - V_ref) τ} ψ_n.

  This file fixes the mathematical model:

  * `ChemLean.ITSP.SpectralSystem` — a complex Hilbert space `H` carrying a normalized,
    mutually orthogonal family of eigenfunctions `ψ_n : ℕ → H` and the kernel energy
    ladder `E_n` (it extends the shared kernel record `ChemLean.Kernel.SpectralModel`,
    so `E_0 ≤ E_n` and the kernel predicate `isGroundLevel n` (`E_n = E_0`) are reused);
  * `ChemLean.ITSP.Normalizable` — the initial state is normalizable: its expansion
    coefficients are square-summable;
  * `ChemLean.ITSP.imaginaryTimeAmplitude`, `imaginaryTimeState`, `normalizedState`,
    `amplitude`, `amplitudeRatio` — the spectral solution and its normalization;
  * `ChemLean.ITSP.groundSpan`, `groundManifold`, `groundComponent`, `excitedState` — the
    ground-state manifold (span and closed span of the ground-level eigenfunctions), the
    projection of the initial state onto it, and the remainder that decays;
  * `ChemLean.ITSP.Hamiltonian` — the operator `Ĥ`, specified by how it acts on
    eigenfunction expansions (used only by the eigenvalue and evolution-equation theorems).

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Spectral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Topology

namespace ChemLean.ITSP

open scoped Classical

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Spectral data of an imaginary-time evolution: normalized, mutually orthogonal
eigenfunctions `ψ_n` of the Hamiltonian (`Ĥ ψ_n = E_n ψ_n`) indexed by the energy ladder
`E_n`.  The ladder is the shared kernel record `ChemLean.Kernel.SpectralModel`, so the
ground-level bound `E_0 ≤ E_n` and the degenerate-ground predicate `isGroundLevel n`
(`E_n = E_0`) are the kernel's. -/
structure SpectralSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    extends ChemLean.Kernel.SpectralModel where
  /-- Normalized eigenfunctions `ψ_n`. -/
  eigenfunction : ℕ → H
  /-- `‖ψ_n‖ = 1`. -/
  eigenfunction_norm : ∀ n, ‖eigenfunction n‖ = 1
  /-- Distinct eigenfunctions are orthogonal: `⟪ψ_m, ψ_n⟫ = 0` for `m ≠ n`. -/
  eigenfunction_orthogonal : ∀ m n, m ≠ n → ⟪eigenfunction m, eigenfunction n⟫ = 0

/-- `Normalizable c`: the expansion coefficients `c` of the initial state are
square-summable, i.e. the initial state `∑' n, c n • ψ_n` is a normalizable state. -/
def Normalizable (c : ℕ → ℂ) : Prop := Summable fun n => ‖c n‖ ^ 2

/-- `unitVector x = x / ‖x‖`: the normalized state `x / ‖x‖` (zero when `x = 0`). -/
def unitVector {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : H) : H :=
  (‖x‖⁻¹) • x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Amplitude (expansion coefficient) of level `n` at imaginary time `τ`:
`c_n(τ) = c_n e^{-(E_n - V) τ}`. -/
def imaginaryTimeAmplitude (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) (n : ℕ) : ℂ :=
  c n * Complex.exp (-(S.energy n - V) * τ : ℝ)

/-- The imaginary-time evolution of the initial state `∑' n, c n • ψ_n`:
`Ψ(τ) = ∑' n, c_n e^{-(E_n - V) τ} ψ_n`. -/
def imaginaryTimeState (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) : H :=
  ∑' n, (imaginaryTimeAmplitude S c V τ n) • S.eigenfunction n

/-- The normalized projection `Ψ(τ) / ‖Ψ(τ)‖`. -/
def normalizedState (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) : H :=
  unitVector (imaginaryTimeState S c V τ)

/-- The amplitude of level `n` in the evolved state: `⟪ψ_n, Ψ(τ)⟫`. -/
def amplitude (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) (n : ℕ) : ℂ :=
  ⟪S.eigenfunction n, imaginaryTimeState S c V τ⟫

/-- An excited amplitude relative to the ground amplitude: `c_n(τ) / c_0(τ)`. -/
def amplitudeRatio (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) (n : ℕ) : ℂ :=
  amplitude S c V τ n / amplitude S c V τ 0

/-- The part of the evolved state carried by the excited (non-ground) levels, with the
overall ground-amplitude factor `e^{-(E_0 - V) τ}` divided out:
`∑'_n (1 - 1_{E_n = E_0}) c_n e^{-(E_n - E_0) τ} ψ_n`. -/
def excitedState (S : SpectralSystem H) (c : ℕ → ℂ) (τ : ℝ) : H :=
  ∑' n, (if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n) •
    S.eigenfunction n

/-- The projection of the initial state onto the ground-state manifold:
`∑'_n 1_{E_n = E_0} c_n • ψ_n`. -/
def groundComponent (S : SpectralSystem H) (c : ℕ → ℂ) : H :=
  ∑' n, (if S.isGroundLevel n then c n else 0) • S.eigenfunction n

/-- The span of the ground-level eigenfunctions `{ψ_n : E_n = E_0}`. -/
def groundSpan (S : SpectralSystem H) : Submodule ℂ H :=
  Submodule.span ℂ {x : H | ∃ n, S.isGroundLevel n ∧ S.eigenfunction n = x}

/-- The ground-state manifold: the closed span of the ground-level eigenfunctions
`{ψ_n : E_n = E_0}`. -/
def groundManifold (S : SpectralSystem H) [CompleteSpace H] : Submodule ℂ H :=
  (groundSpan S).topologicalClosure

/-- The Hamiltonian `Ĥ`: a linear operator on the state space that is diagonal in the
eigenfunction basis, i.e. acts term by term on every convergent eigenfunction expansion
whose image expansion converges.  In particular `Ĥ ψ_n = E_n • ψ_n` (see
`ChemLean.ITSP.SpectralSystem.Hamiltonian_eigen`). -/
structure Hamiltonian (S : SpectralSystem H) where
  /-- `Ĥ` as a `ℂ`-linear operator on the state space `H`. -/
  op : H →ₗ[ℂ] H
  /-- `Ĥ` acts term by term on convergent eigenfunction expansions. -/
  diag (a : ℕ → ℂ) (ha : Summable fun n => a n • S.eigenfunction n)
    (hE : Summable fun n => (S.energy n * a n) • S.eigenfunction n) :
    op (∑' n, a n • S.eigenfunction n) = ∑' n, (S.energy n * a n) • S.eigenfunction n

end

end ChemLean.ITSP
