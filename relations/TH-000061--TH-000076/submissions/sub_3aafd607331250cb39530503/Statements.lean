import Definitions

/-!
# ChemRelation — statements

The relation is a `conditionalComposition`. The right endpoint's exact-state
derivative core is applied to an abstract parameter-dependent operator family
whose expectation curve is identified with the diagonal Slater–Condon energy of
one determinant. The resulting expectation of the operator derivative is then
evaluated by the left endpoint's diagonal Slater–Condon rule.
-/

noncomputable section

namespace ChemRelation

open SCOND
open ChemLean.Theory.HellmannFeynman
open scoped RealInnerProductSpace

/-- Exact-state derivative core of Hellmann–Feynman for an abstract
parameter-dependent operator family and an expectation bridge. -/
def hfExactStateStatement : Prop :=
  ∀ {Hilbert : Type} [NormedAddCommGroup Hilbert] [InnerProductSpace ℝ Hilbert]
    {A : ℝ → Hilbert →L[ℝ] Hilbert} {ψ : Hilbert} {dA : Hilbert →L[ℝ] Hilbert} {lam : ℝ}
    {E : ℝ → ℝ} {dE : ℝ},
    IsParameterDerivative A dA lam →
    HasDerivAt E dE lam →
    (fun t : ℝ => ⟪ψ, A t ψ⟫) =ᶠ[nhds lam] E →
    dE = ⟪ψ, dA ψ⟫

/-- The diagonal Slater–Condon rule evaluated on the parameter-dependent
integrals at time `t`. -/
def scondDiagonalStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (t : ℝ),
    (∀ p q, h t p q = h t q p) →
    (∀ p q r s, w t p q r s = w t q p s r) →
    scondEnergy h w S t =
      (∑ i ∈ S, h t i i) +
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), SCOND.wbar (w t) i j i j

/-- Derivative of the diagonal Slater–Condon energy equals the Slater–Condon
matrix element with derivative one- and two-electron integrals. -/
def scondDerivativeStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (lam : ℝ)
    (dh : ι → ι → ℝ) (dw : ι → ι → ι → ι → ℝ),
    (∀ p q, HasDerivAt (fun t => h t p q) (dh p q) lam) →
    (∀ p q r s, HasDerivAt (fun t => w t p q r s) (dw p q r s) lam) →
    HasDerivAt (fun t => scondEnergy h w S t) (SCOND.me dh dw S S) lam

/-- Conditional composition: the exact-state derivative identity and the
diagonal Slater–Condon evaluation of the derivative expectation give the
derivative of the determinant energy as the explicit Slater–Condon sum of
derivative integrals. -/
def scondHfCompositionStatement : Prop :=
  ∀ {Hilbert : Type} [NormedAddCommGroup Hilbert] [InnerProductSpace ℝ Hilbert]
    {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {h : ℝ → ι → ι → ℝ} {w : ℝ → ι → ι → ι → ι → ℝ} (S : Finset ι)
    {dh : ι → ι → ℝ} {dw : ι → ι → ι → ι → ℝ}
    {A : ℝ → Hilbert →L[ℝ] Hilbert} {ψ : Hilbert} {dA : Hilbert →L[ℝ] Hilbert} {lam : ℝ},
    IsParameterDerivative A dA lam →
    (∀ t : ℝ, ⟪ψ, A t ψ⟫ = scondEnergy h w S t) →
    (⟪ψ, dA ψ⟫ = SCOND.me dh dw S S) →
    {dE : ℝ} → HasDerivAt (fun t => scondEnergy h w S t) dE lam →
    (∀ p q, dh p q = dh q p) →
    (∀ p q r s, dw p q r s = dw q p s r) →
    dE = (∑ i ∈ S, dh i i) +
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), SCOND.wbar dw i j i j

/-- Explicit derivative formula for the diagonal Slater–Condon energy,
conditional on differentiability of the one- and two-electron integrals. -/
def scondDerivativeFormulaStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (lam : ℝ)
    (dh : ι → ι → ℝ) (dw : ι → ι → ι → ι → ℝ),
    (∀ p q, HasDerivAt (fun t => h t p q) (dh p q) lam) →
    (∀ p q r s, HasDerivAt (fun t => w t p q r s) (dw p q r s) lam) →
    (∀ p q, dh p q = dh q p) →
    (∀ p q r s, dw p q r s = dw q p s r) →
    HasDerivAt (fun t => scondEnergy h w S t)
      ((∑ i ∈ S, dh i i) +
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), SCOND.wbar dw i j i j) lam

/-- Composite relation result. -/
def ResultStatement : Prop :=
  hfExactStateStatement ∧ scondDiagonalStatement ∧ scondDerivativeStatement ∧
    scondHfCompositionStatement ∧ scondDerivativeFormulaStatement

/-- Concrete one-determinant witness and scalar operator derivative at `t=0`. -/
def witnessStatement : Prop :=
  witnessEnergy 0 = 0 ∧
  witnessEnergy 1 = 1 ∧
  (SCOND.me (fun (_ _ : Fin 3) => (1 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
    witnessS witnessS = 1) ∧
  IsParameterDerivative (fun t : ℝ => t • (1 : ℝ →L[ℝ] ℝ))
    ((1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) 0 ∧
  HasDerivAt witnessEnergy 1 0 ∧
  (1 : ℝ) = ⟪(1 : ℝ), ((1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) (1 : ℝ)⟫

end ChemRelation
