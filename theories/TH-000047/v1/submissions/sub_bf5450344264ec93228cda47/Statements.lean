import Definitions

/-!
# Mark–Houwink equation (TH-000047): statements

The Mark–Houwink equation itself, $[\eta] = K\,M_v^{\,a}$, is an empirical law
about polymer solutions. It is formalized as the predicate `holds` on the data
of a `World` (see `Definitions.lean`); whether a real system obeys it is a
question of experiment, not of mathematics, and is not claimed here.

What *is* claimed, and proved in `Theory.lean`, are the exact mathematical
consequences of that equation, together with the non-emptiness and
non-triviality of the statement:

* `main` (S1): the equation is equivalent to its log–log form, with $K > 0$;
* `constantsUnique` (S2): the constants of a specified system are unique;
* `twoPoint` (S3): two samples of different molecular weight determine $a$ and $K$;
* `inverse` (S4): for $a \neq 0$ the molecular weight is recovered from $[\eta]$;
* `monotonicity` (S5): the direction of the dependence is the sign of $a$;
* `consistent` (S6): the statement is satisfiable, with constants that vary with
  solvent and with temperature;
* `empirical` (S7): the statement is not a tautology; positive data exist for
  which no constants $K,a$ work;
* `allSystems` (S8): the equation in every system at once;
* `constantsAsFunctions` (S9): the constants are unique as functions of the system.
-/

namespace MarkHouwink.Statements

/-- **S1 (log–log form).** For every world and every specified system, the
Mark–Houwink equation $[\eta] = K\,M_v^{a}$ holds for all samples if and only if
$K > 0$ and $\ln[\eta] = \ln K + a\,\ln M_v$ holds for all samples. -/
def main : Prop :=
  ∀ (w : World) (s : System), holds w s ↔ 0 < w.K s ∧ logLinear w s

/-- **S2 (uniqueness of the constants).** If a specified system obeys the
Mark–Houwink equation with its constants $K,a$, then any constants $k,\alpha$
that also satisfy $[\eta] = k\,M_v^{\alpha}$ for the same system coincide with
them: $k = K$ and $\alpha = a$. -/
def constantsUnique : Prop :=
  ∀ (w : World) (s : System) (k α : ℝ),
    holds w s → holdsWith w.eta s k α → w.K s = k ∧ w.a s = α

/-- **S3 (two samples determine the constants).** In a specified system obeying
the equation, any two samples with $M_{v,1} \neq M_{v,2}$ determine the
constants:
$$a = \frac{\ln[\eta]_1 - \ln[\eta]_2}{\ln M_{v,1} - \ln M_{v,2}},
\qquad K = \frac{[\eta]_1}{M_{v,1}^{\,a}}.$$ -/
def twoPoint : Prop :=
  ∀ (w : World) (s : System) (x₁ x₂ : Sample), holds w s → x₁.Mv ≠ x₂.Mv →
    w.a s = (Real.log (w.eta s x₁) - Real.log (w.eta s x₂)) /
      (Real.log x₁.Mv - Real.log x₂.Mv)
    ∧ w.K s = w.eta s x₁ / x₁.Mv ^ w.a s

/-- **S4 (inversion).** In a specified system obeying the equation with
$a \neq 0$, every sample's viscosity-average molecular weight is recovered from
its intrinsic viscosity: $M_v = ([\eta]/K)^{1/a}$. -/
def inverse : Prop :=
  ∀ (w : World) (s : System), holds w s → w.a s ≠ 0 →
    ∀ x : Sample, x.Mv = (w.eta s x / w.K s) ^ (1 / w.a s)

/-- **S5 (direction of the dependence).** In a specified system obeying the
equation, the intrinsic viscosity is strictly increasing in $M_v$ exactly when
$a > 0$, strictly decreasing exactly when $a < 0$, and constant (equal to $K$)
exactly when $a = 0$. -/
def monotonicity : Prop :=
  ∀ (w : World) (s : System), holds w s →
    ((∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → w.eta s x₁ < w.eta s x₂) ↔ 0 < w.a s)
    ∧ ((∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → w.eta s x₂ < w.eta s x₁) ↔ w.a s < 0)
    ∧ ((∀ x : Sample, w.eta s x = w.K s) ↔ w.a s = 0)

/-- **S6 (non-emptiness).** There is a world obeying the Mark–Houwink equation
in every system, in which two systems differing only in the solvent have
different constants $K$, and two systems differing only in the temperature have
different exponents $a$. -/
def consistent : Prop :=
  ∃ w : World, holdsAll w
    ∧ w.K ⟨1, 1, 298⟩ ≠ w.K ⟨1, 2, 298⟩
    ∧ w.a ⟨1, 1, 298⟩ ≠ w.a ⟨1, 1, 310⟩

/-- **S7 (non-triviality).** The Mark–Houwink equation is not a tautology:
there is a world with positive intrinsic viscosities in which no constants
$K,a$ satisfy the equation for any system. -/
def empirical : Prop :=
  ∃ w : World, ∀ (s : System) (k α : ℝ), ¬ holdsWith w.eta s k α

/-- **S8 (all systems).** For every world, the equation holds in every system
if and only if in every system $K > 0$ and the log–log form holds. -/
def allSystems : Prop :=
  ∀ w : World, holdsAll w ↔ ∀ s : System, 0 < w.K s ∧ logLinear w s

/-- **S9 (constants as functions of the system).** If the equation holds in
every system, then the constants are unique as functions of the system: the
dependence of $K$ and $a$ on the system is well defined. -/
def constantsAsFunctions : Prop :=
  ∀ (w : World), holdsAll w → ∀ f g : System → ℝ,
    (∀ s, holdsWith w.eta s (f s) (g s)) → f = w.K ∧ g = w.a

end MarkHouwink.Statements
