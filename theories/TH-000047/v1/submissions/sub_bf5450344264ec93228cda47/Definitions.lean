import Mathlib

/-!
# Mark–Houwink equation (TH-000047): vocabulary

The Theory Card states, for a specified polymer–solvent–temperature system, the
Mark–Houwink equation

$$[\eta] = K\,M_v^{\,a},$$

where $[\eta]$ is the intrinsic viscosity, $M_v$ is the viscosity-average
molecular weight, and $K,a$ are system-dependent constants.

This file fixes the vocabulary in which that sentence is expressed:

* `MarkHouwink.System`: a polymer–solvent–temperature system, the *specified system*;
* `MarkHouwink.Sample`: a polymer sample carrying its viscosity-average molecular
  weight $M_v$;
* `MarkHouwink.World`: the measured intrinsic viscosities $[\eta]$ together with
  the system-dependent constants $K$ and $a$;
* `MarkHouwink.holdsWith`, `MarkHouwink.holds`: the Mark–Houwink equation itself.

Nothing in this file is assumed about actual polymer solutions: a `World` is
data, and the equation is a predicate on that data.
-/

namespace MarkHouwink

/-- A polymer–solvent–temperature system: the *specified system* of the
Mark–Houwink equation. -/
structure System where
  /-- Identifier of the polymer. -/
  polymer : ℕ
  /-- Identifier of the solvent. -/
  solvent : ℕ
  /-- Temperature. -/
  T : ℝ

/-- A polymer sample in a given system, carrying its viscosity-average
molecular weight $M_v$. -/
structure Sample where
  /-- Viscosity-average molecular weight $M_v$. -/
  Mv : ℝ
  /-- A molecular weight is positive. -/
  Mv_pos : 0 < Mv

/-- The data of a Mark–Houwink study: what is measured, and the constants. -/
structure World where
  /-- Intrinsic viscosity $[\eta]$ of a sample in a system. -/
  eta : System → Sample → ℝ
  /-- Intrinsic viscosity is positive. -/
  eta_pos : ∀ s x, 0 < eta s x
  /-- The Mark–Houwink constant $K$ of each system. -/
  K : System → ℝ
  /-- The Mark–Houwink exponent $a$ of each system. -/
  a : System → ℝ

/-- The Mark–Houwink equation $[\eta] = k\,M_v^{\alpha}$ for a specified system
with explicit constants: every sample of the system satisfies it. -/
def holdsWith (eta : System → Sample → ℝ) (s : System) (k α : ℝ) : Prop :=
  ∀ x : Sample, eta s x = k * x.Mv ^ α

/-- The Mark–Houwink equation $[\eta] = K\,M_v^{a}$ for a specified system,
with the constants of that system. -/
def holds (w : World) (s : System) : Prop :=
  holdsWith w.eta s (w.K s) (w.a s)

/-- The Mark–Houwink equation for every system, each with its own constants. -/
def holdsAll (w : World) : Prop :=
  ∀ s : System, holds w s

/-- The log–log form of the Mark–Houwink equation:
$\ln[\eta] = \ln K + a\,\ln M_v$. -/
def logLinear (w : World) (s : System) : Prop :=
  ∀ x : Sample, Real.log (w.eta s x) = Real.log (w.K s) + w.a s * Real.log x.Mv

end MarkHouwink
