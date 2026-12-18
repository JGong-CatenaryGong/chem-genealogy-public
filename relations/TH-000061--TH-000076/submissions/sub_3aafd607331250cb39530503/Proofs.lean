import Statements

/-!
# ChemRelation — proofs

The right endpoint's exact-state derivative core
(`HellmannFeynmanConfiguration.expectation_hasDerivAt`) gives the equality
between the derivative of the energy curve and the expectation of the operator
derivative. The left endpoint's diagonal Slater–Condon theorem `SCOND.me_diag`
identifies both the energy and the derivative expectation with sums of one- and
two-electron integrals (and their derivatives).
-/

noncomputable section

namespace ChemRelation

open SCOND
open ChemLean.Theory.HellmannFeynman
open scoped RealInnerProductSpace

/-- Derivative of the diagonal Slater–Condon matrix element from derivatives of
the one- and two-electron integrals. -/
theorem scondEnergy_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (lam : ℝ)
    (dh : ι → ι → ℝ) (dw : ι → ι → ι → ι → ℝ)
    (hh : ∀ p q, HasDerivAt (fun t => h t p q) (dh p q) lam)
    (hw : ∀ p q r s, HasDerivAt (fun t => w t p q r s) (dw p q r s) lam) :
    HasDerivAt (fun t => scondEnergy h w S t) (SCOND.me dh dw S S) lam := by
  unfold scondEnergy SCOND.me
  have h1 : HasDerivAt (fun t : ℝ =>
      ∑ p, ∑ q, h t p q * SCOND.meAt S (SCOND.oneStep p q S))
      (∑ p, ∑ q, dh p q * SCOND.meAt S (SCOND.oneStep p q S)) lam := by
    apply HasDerivAt.fun_sum
    intro p hp
    apply HasDerivAt.fun_sum
    intro q hq
    exact (hh p q).mul_const _
  have h2 : HasDerivAt (fun t : ℝ =>
      ∑ p, ∑ q, ∑ r, ∑ s, w t p q r s * SCOND.meAt S (SCOND.twoStep p q r s S))
      (∑ p, ∑ q, ∑ r, ∑ s, dw p q r s * SCOND.meAt S (SCOND.twoStep p q r s S)) lam := by
    apply HasDerivAt.fun_sum
    intro p hp
    apply HasDerivAt.fun_sum
    intro q hq
    apply HasDerivAt.fun_sum
    intro r hr
    apply HasDerivAt.fun_sum
    intro s hs
    exact (hw p q r s).mul_const _
  have h2' := h2.const_mul (1 / 2 : ℝ)
  convert h1.add h2' using 1

/-- The diagonal Slater–Condon rule on the parameter-dependent integrals. -/
theorem scondDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (t : ℝ)
    (hh : ∀ p q, h t p q = h t q p)
    (hw : ∀ p q r s, w t p q r s = w t q p s r) :
    scondEnergy h w S t =
      (∑ i ∈ S, h t i i) +
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), SCOND.wbar (w t) i j i j := by
  unfold scondEnergy
  exact SCOND.me_diag (h t) (w t) S hh hw

/-- The derivative of the diagonal Slater–Condon energy is the Slater–Condon
matrix element built from the derivative integrals. -/
theorem scondDerivative {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (lam : ℝ)
    (dh : ι → ι → ℝ) (dw : ι → ι → ι → ι → ℝ)
    (hh : ∀ p q, HasDerivAt (fun t => h t p q) (dh p q) lam)
    (hw : ∀ p q r s, HasDerivAt (fun t => w t p q r s) (dw p q r s) lam) :
    HasDerivAt (fun t => scondEnergy h w S t) (SCOND.me dh dw S S) lam :=
  scondEnergy_hasDerivAt h w S lam dh dw hh hw

/-- A scalar energy family supplies a parameter-differential scalar operator on
the one-dimensional real Hilbert space. -/
lemma scalar_isParameterDerivative {E : ℝ → ℝ} {de lam : ℝ}
    (h : HasDerivAt E de lam) :
    IsParameterDerivative (fun t : ℝ => E t • (1 : ℝ →L[ℝ] ℝ))
      (de • (1 : ℝ →L[ℝ] ℝ)) lam := by
  unfold IsParameterDerivative
  have hA : HasDerivAt (fun t : ℝ => E t • (1 : ℝ →L[ℝ] ℝ))
      (de • (1 : ℝ →L[ℝ] ℝ)) lam := h.smul_const (1 : ℝ →L[ℝ] ℝ)
  convert hA.hasFDerivAt using 1
  ext x
  simp [ContinuousLinearMap.smulRight_apply]

/-- Exact-state derivative core of Hellmann–Feynman from the right interface
(the underlying `expectation_hasDerivAt` theorem and its bridge condition). -/
theorem hfExactState {Hilbert : Type} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℝ Hilbert]
    {A : ℝ → Hilbert →L[ℝ] Hilbert} {ψ : Hilbert} {dA : Hilbert →L[ℝ] Hilbert} {lam : ℝ}
    {E : ℝ → ℝ} {dE : ℝ}
    (hdA : IsParameterDerivative A dA lam)
    (hdE : HasDerivAt E dE lam)
    (hbridge : (fun t : ℝ => ⟪ψ, A t ψ⟫) =ᶠ[nhds lam] E) :
    dE = ⟪ψ, dA ψ⟫ := by
  have hExp := HellmannFeynmanConfiguration.expectation_hasDerivAt A ψ hdA
  have hsame := HasDerivAt.congr_of_eventuallyEq hExp hbridge.symm
  exact hdE.unique hsame

/-- Conditional composition: the abstract Hellmann–Feynman derivative identity
followed by the diagonal Slater–Condon rule for the derivative expectation. -/
theorem scondHfComposition
    {Hilbert : Type} [NormedAddCommGroup Hilbert] [InnerProductSpace ℝ Hilbert]
    {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {h : ℝ → ι → ι → ℝ} {w : ℝ → ι → ι → ι → ι → ℝ} (S : Finset ι)
    {dh : ι → ι → ℝ} {dw : ι → ι → ι → ι → ℝ}
    {A : ℝ → Hilbert →L[ℝ] Hilbert} {ψ : Hilbert} {dA : Hilbert →L[ℝ] Hilbert} {lam : ℝ}
    (hdA : IsParameterDerivative A dA lam)
    (hbridgeA : ∀ t : ℝ, ⟪ψ, A t ψ⟫ = scondEnergy h w S t)
    (hbridge_dA : ⟪ψ, dA ψ⟫ = SCOND.me dh dw S S)
    {dE : ℝ} (hdE : HasDerivAt (fun t => scondEnergy h w S t) dE lam)
    (dhsym : ∀ p q, dh p q = dh q p)
    (dwsym : ∀ p q r s, dw p q r s = dw q p s r) :
    dE = (∑ i ∈ S, dh i i) +
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), SCOND.wbar dw i j i j := by
  have hbridge : (fun t : ℝ => ⟪ψ, A t ψ⟫) =ᶠ[nhds lam]
      (fun t : ℝ => scondEnergy h w S t) :=
    Filter.EventuallyEq.of_eq (funext hbridgeA)
  have hHF := hfExactState hdA hdE hbridge
  rw [hHF, hbridge_dA]
  exact SCOND.me_diag dh dw S dhsym dwsym

/-- Explicit derivative formula for the diagonal Slater–Condon energy. -/
theorem scondDerivativeFormula {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (lam : ℝ)
    (dh : ι → ι → ℝ) (dw : ι → ι → ι → ι → ℝ)
    (hh : ∀ p q, HasDerivAt (fun t => h t p q) (dh p q) lam)
    (hw : ∀ p q r s, HasDerivAt (fun t => w t p q r s) (dw p q r s) lam)
    (dhsym : ∀ p q, dh p q = dh q p)
    (dwsym : ∀ p q r s, dw p q r s = dw q p s r) :
    HasDerivAt (fun t => scondEnergy h w S t)
      ((∑ i ∈ S, dh i i) +
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), SCOND.wbar dw i j i j) lam := by
  have h := scondDerivative h w S lam dh dw hh hw
  rwa [SCOND.me_diag dh dw S dhsym dwsym] at h

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨hfExactState, scondDiagonal, scondDerivative, scondHfComposition, scondDerivativeFormula⟩

/-- The witness determinant energy is the identity function of the parameter. -/
lemma witnessEnergy_eq (t : ℝ) : witnessEnergy t = t := by
  unfold witnessEnergy scondEnergy witnessH witnessW witnessS
  have h := SCOND.nontrivial_diag_singleton
    (fun (_ _ : Fin 3) => t) (fun _ _ _ _ => (0 : ℝ))
    (by intro a b; rfl) (by intro a b c d; rfl)
  simpa using h

/-- The witness Slater–Condon derivative integral expectation is `1`. -/
lemma witnessMeOne :
    SCOND.me (fun (_ _ : Fin 3) => (1 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
      witnessS witnessS = 1 := by
  unfold witnessS
  have h := SCOND.nontrivial_diag_singleton
    (fun (_ _ : Fin 3) => (1 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
    (by intro a b; rfl) (by intro a b c d; rfl)
  simpa using h

/-- Concrete witness: at `t=0` the determinant energy is `0`, at `t=1` it is `1`,
the derivative is `1`, and the scalar HF operator derivative `1 • I` has
expectation `1` on the unit state. -/
theorem witness : witnessStatement := by
  have hE0 : witnessEnergy 0 = 0 := by simpa using witnessEnergy_eq 0
  have hE1 : witnessEnergy 1 = 1 := by simpa using witnessEnergy_eq 1
  have hMe := witnessMeOne
  have hscal : IsParameterDerivative (fun t : ℝ => t • (1 : ℝ →L[ℝ] ℝ))
      ((1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) 0 := by
    have hid : HasDerivAt (id : ℝ → ℝ) (1 : ℝ) 0 := hasDerivAt_id 0
    simpa using scalar_isParameterDerivative hid
  have hder : HasDerivAt witnessEnergy 1 0 := by
    have hfun : witnessEnergy = (fun t : ℝ => t) := funext witnessEnergy_eq
    rw [hfun]
    exact hasDerivAt_id 0
  have hinner : (1 : ℝ) = ⟪(1 : ℝ), ((1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) (1 : ℝ)⟫ := by
    norm_num [real_inner_self_eq_norm_sq]
  exact ⟨hE0, hE1, hMe, hscal, hder, hinner⟩

end ChemRelation
