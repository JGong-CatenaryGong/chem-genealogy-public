import ChemLean.Kernel.Kinetics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Deficiency-zero networks: structural data and complex flows

The deficiency of a mass-action reaction network is `δ = m - ℓ - s`, where `m` is
the number of distinct complexes, `ℓ` the number of linkage classes and `s` the
rank of the net stoichiometric matrix. This file records that structural data,
the complex-level in/out flows of a network of first-order reactions, and the
deficiency arithmetic used by the deficiency-zero theorem.
-/

open Finset
open scoped BigOperators

namespace D0T

/-- Structural data of a mass-action reaction network.

`m` complexes, `ell` linkage classes, `s` the rank of the net stoichiometric
matrix. Feinberg's rank inequality `s + ℓ ≤ m` is recorded as a field, so the
deficiency below is never truncated. -/
structure NetworkData where
  m : ℕ
  ell : ℕ
  s : ℕ
  rank_le : s + ell ≤ m
  deriving Repr

/-- Feinberg's deficiency `δ = m - ℓ - s`. -/
def deficiency (N : NetworkData) : ℕ := N.m - N.ell - N.s

/-- A reaction network on a finite complex type `ι`: a finite set of directed
reaction pairs `(source, target)` and a rate law for each of them.

The rate law is taken from the shared kernel interface
`ChemLean.Kernel.RateLaw`, so a reaction rate is a scalar function of a scalar
concentration only (first-order in the source complex). -/
structure ComplexNetwork (ι : Type) [Fintype ι] [DecidableEq ι] where
  reactions : Finset (ι × ι)
  rateLaw : ι × ι → ChemLean.Kernel.RateLaw

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rate of the reaction `r` at the concentration vector `x`, first order in the
source complex `r.1`. -/
noncomputable def flowRate (N : ComplexNetwork ι) (x : ι → ℝ) (r : ι × ι) : ℝ :=
  (N.rateLaw r).rate (x r.1)

/-- Total rate flowing **into** the complex `c`. -/
noncomputable def inFlow (N : ComplexNetwork ι) (x : ι → ℝ) (c : ι) : ℝ :=
  (N.reactions.filter (fun r => r.2 = c)).sum (fun r => flowRate N x r)

/-- Total rate flowing **out of** the complex `c`. -/
noncomputable def outFlow (N : ComplexNetwork ι) (x : ι → ℝ) (c : ι) : ℝ :=
  (N.reactions.filter (fun r => r.1 = c)).sum (fun r => flowRate N x r)

/-- Net complex flow at `c`: inflow minus outflow. -/
noncomputable def netFlow (N : ComplexNetwork ι) (x : ι → ℝ) (c : ι) : ℝ :=
  inFlow N x c - outFlow N x c

/-- Complex balance: every complex has as much inflow as outflow. -/
def ComplexBalanced (N : ComplexNetwork ι) (x : ι → ℝ) : Prop :=
  ∀ c, inFlow N x c = outFlow N x c

/-- The weighted total flux `∑_r (w_{t(r)} - w_{s(r)}) v_r`: the pairing of the
net stoichiometric matrix with a weight vector `w` and the reaction rates. -/
noncomputable def weightedFlux (N : ComplexNetwork ι) (w : ι → ℝ) (x : ι → ℝ) : ℝ :=
  N.reactions.sum (fun r => (w r.2 - w r.1) * flowRate N x r)

/-- First-order rate law `v = k·a` with the kernel's `RateLaw` interface. -/
noncomputable def firstOrderRateLaw (k : ℝ) : ChemLean.Kernel.RateLaw where
  rate := fun a => k * a

/-- The two-complex reversible network `A ⇌ B` with forward rate constant `kf`
and backward rate constant `kb`. -/
noncomputable def twoStateNetwork (kf kb : ℝ) : ComplexNetwork (Fin 2) where
  reactions := {(0, 1), (1, 0)}
  rateLaw := fun r =>
    if r.1 = (0 : Fin 2) then firstOrderRateLaw kf else firstOrderRateLaw kb

end D0T
