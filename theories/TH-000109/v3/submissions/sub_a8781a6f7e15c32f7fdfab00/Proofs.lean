/-
  TH-000109 -- Maxwell Relations from Exact Differentials
  Proofs.lean -- Lean 4.36.0 / mathlib v4.36.0

  The mathematical core is the symmetry of the second Fréchet derivative of a `C²` map
  (`ContDiffAt.isSymmSndFDerivAt` in mathlib), transported to the classical iterated
  one-variable partial derivatives `partial₁₂` / `partial₂₁` of `Definitions.lean`.
  The four Maxwell relations of the Theory Card are then read off from the explicit
  conjugate-variable fields of the four potential models.
-/
import Statements
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

open scoped Topology

namespace MaxwellR

/-! ### Transport between slice derivatives and the Fréchet derivative -/

private lemma pderiv₁_eq_fderiv {f : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hf : DifferentiableAt ℝ f y) :
    pderiv₁ f y = fderiv ℝ f y (1, 0) := by
  have hslice : HasFDerivAt (fun s : ℝ => (s, y.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) y.1 :=
    (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
  have hcomp : HasFDerivAt (fun s : ℝ => f (s, y.2))
      ((fderiv ℝ f y).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) y.1 :=
    hf.hasFDerivAt.comp y.1 hslice
  change fderiv ℝ (fun s : ℝ => f (s, y.2)) y.1 1 = fderiv ℝ f y (1, 0)
  rw [hcomp.fderiv]
  simp

private lemma pderiv₂_eq_fderiv {f : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hf : DifferentiableAt ℝ f y) :
    pderiv₂ f y = fderiv ℝ f y (0, 1) := by
  have hslice : HasFDerivAt (fun t : ℝ => (y.1, t))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) y.2 :=
    (hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2)
  have hcomp : HasFDerivAt (fun t : ℝ => f (y.1, t))
      ((fderiv ℝ f y).comp ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) y.2 :=
    hf.hasFDerivAt.comp y.2 hslice
  change fderiv ℝ (fun t : ℝ => f (y.1, t)) y.2 1 = fderiv ℝ f y (0, 1)
  rw [hcomp.fderiv]
  simp

/-! ### Symmetry of the mixed second partial derivatives -/

/-- Equality of the two mixed second partial derivatives of a potential that is `C²` at
    the point.  This is the integrability condition stated by the Theory Card. -/
theorem partial₁₂_eq_partial₂₁ {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f x) :
    partial₁₂ f x = partial₂₁ f x := by
  -- `f` is differentiable on a neighbourhood of `x`.
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
  -- `fderiv ℝ f` is differentiable at `x`, so the second Fréchet derivative exists.
  have hA : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  -- Derivative of `y ↦ fderiv ℝ f y v` for a fixed direction `v`.
  have happly : ∀ v : ℝ × ℝ,
      HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
    intro v
    have h := hA.clm_apply (hasFDerivAt_const v x)
    simpa using h
  -- Slices along the two coordinate axes.
  have hsnd : HasFDerivAt (fun t : ℝ => (x.1, t))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hfst : HasFDerivAt (fun s : ℝ => (s, x.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have d1 : deriv (fun t => fderiv ℝ f (x.1, t) (1, 0)) x.2 =
      fderiv ℝ (fderiv ℝ f) x (0, 1) (1, 0) := by
    have h := (happly (1, 0)).comp x.2 hsnd
    have hfun : (fun t : ℝ => fderiv ℝ f (x.1, t) (1, 0)) =
        ((fun y : ℝ × ℝ => fderiv ℝ f y (1, 0)) ∘ fun t : ℝ => (x.1, t)) := rfl
    change fderiv ℝ (fun t => fderiv ℝ f (x.1, t) (1, 0)) x.2 1 = _
    rw [hfun, h.fderiv]
    simp
  have d2 : deriv (fun s => fderiv ℝ f (s, x.2) (0, 1)) x.1 =
      fderiv ℝ (fderiv ℝ f) x (1, 0) (0, 1) := by
    have h := (happly (0, 1)).comp x.1 hfst
    have hfun : (fun s : ℝ => fderiv ℝ f (s, x.2) (0, 1)) =
        ((fun y : ℝ × ℝ => fderiv ℝ f y (0, 1)) ∘ fun s : ℝ => (s, x.2)) := rfl
    change fderiv ℝ (fun s => fderiv ℝ f (s, x.2) (0, 1)) x.1 1 = _
    rw [hfun, h.fderiv]
    simp
  -- Replace the Fréchet derivatives by the slice derivatives on a neighbourhood.
  have e1 : (fun t : ℝ => pderiv₁ f (x.1, t)) =ᶠ[𝓝 x.2]
      (fun t : ℝ => fderiv ℝ f (x.1, t) (1, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (hdiff.mono fun y hy => pderiv₁_eq_fderiv hy)
  have e2 : (fun s : ℝ => pderiv₂ f (s, x.2)) =ᶠ[𝓝 x.1]
      (fun s : ℝ => fderiv ℝ f (s, x.2) (0, 1)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (hdiff.mono fun y hy => pderiv₂_eq_fderiv hy)
  unfold partial₁₂ partial₂₁
  rw [e1.deriv_eq, e2.deriv_eq, d1, d2]
  exact (hf.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)

/-- The interchange statement of `Statements.lean` holds for every `C²` potential. -/
theorem mixedPartialsInterchange_of_contDiffAt {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) : MixedPartialsInterchange f x :=
  partial₁₂_eq_partial₂₁ hf

/-- Applicability boundary.  If the two mixed second partial derivatives disagree at `x`,
    then the potential cannot be `C²` at `x`.  This is the contrapositive of the
    interchange theorem and covers the first-order phase transitions and other
    singularities excluded by the Theory Card. -/
theorem not_contDiffAt_of_mixedPartialsFail {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (h : MixedPartialsFail f x) : ¬ ContDiffAt ℝ 2 f x := by
  intro hf
  exact h (partial₁₂_eq_partial₂₁ hf)

/-! ### The four Maxwell relations -/

private lemma deriv_neg_fun {g : ℝ → ℝ} (z : ℝ) :
    deriv (fun s : ℝ => -g s) z = -deriv g z :=
  deriv.neg

/-- Maxwell relation from the internal energy: `(∂T/∂V)_{S,n} = -(∂p/∂S)_{V,n}`. -/
theorem maxwell_from_U (M : InternalEnergyModel) (x : ℝ × ℝ) (h : ContDiffAt ℝ 2 M.U x) :
    MaxwellFromU M x := by
  have hT : (fun V : ℝ => M.T (x.1, V)) = (fun V : ℝ => pderiv₁ M.U (x.1, V)) := by
    funext V; exact M.T_eq (x.1, V)
  have hp : (fun S : ℝ => M.p (S, x.2)) = (fun S : ℝ => -pderiv₂ M.U (S, x.2)) := by
    funext S; exact M.p_eq (S, x.2)
  have h1 : deriv (fun V : ℝ => M.T (x.1, V)) x.2 = partial₁₂ M.U x := by
    rw [hT]; rfl
  have h2 : deriv (fun S : ℝ => M.p (S, x.2)) x.1 = -partial₂₁ M.U x := by
    rw [hp, deriv_neg_fun]; rfl
  unfold MaxwellFromU
  rw [h1, h2]
  simp only [partial₁₂_eq_partial₂₁ h, neg_neg]

/-- Maxwell relation from the Helmholtz energy: `(∂S/∂V)_{T,n} = (∂p/∂T)_{V,n}`. -/
theorem maxwell_from_F (M : HelmholtzModel) (x : ℝ × ℝ) (h : ContDiffAt ℝ 2 M.F x) :
    MaxwellFromF M x := by
  have hS : (fun V : ℝ => M.S (x.1, V)) = (fun V : ℝ => -pderiv₁ M.F (x.1, V)) := by
    funext V; exact M.S_eq (x.1, V)
  have hp : (fun T : ℝ => M.p (T, x.2)) = (fun T : ℝ => -pderiv₂ M.F (T, x.2)) := by
    funext T; exact M.p_eq (T, x.2)
  have h1 : deriv (fun V : ℝ => M.S (x.1, V)) x.2 = -partial₁₂ M.F x := by
    rw [hS, deriv_neg_fun]; rfl
  have h2 : deriv (fun T : ℝ => M.p (T, x.2)) x.1 = -partial₂₁ M.F x := by
    rw [hp, deriv_neg_fun]; rfl
  unfold MaxwellFromF
  rw [h1, h2]
  simp only [partial₁₂_eq_partial₂₁ h]

/-- Maxwell relation from the enthalpy: `(∂T/∂p)_{S,n} = (∂V/∂S)_{p,n}`. -/
theorem maxwell_from_H (M : EnthalpyModel) (x : ℝ × ℝ) (h : ContDiffAt ℝ 2 M.H x) :
    MaxwellFromH M x := by
  have hT : (fun p : ℝ => M.T (x.1, p)) = (fun p : ℝ => pderiv₁ M.H (x.1, p)) := by
    funext p; exact M.T_eq (x.1, p)
  have hV : (fun S : ℝ => M.V (S, x.2)) = (fun S : ℝ => pderiv₂ M.H (S, x.2)) := by
    funext S; exact M.V_eq (S, x.2)
  have h1 : deriv (fun p : ℝ => M.T (x.1, p)) x.2 = partial₁₂ M.H x := by
    rw [hT]; rfl
  have h2 : deriv (fun S : ℝ => M.V (S, x.2)) x.1 = partial₂₁ M.H x := by
    rw [hV]; rfl
  unfold MaxwellFromH
  rw [h1, h2]
  simp only [partial₁₂_eq_partial₂₁ h]

/-- Maxwell relation from the Gibbs energy: `(∂S/∂p)_{T,n} = -(∂V/∂T)_{p,n}`. -/
theorem maxwell_from_G (M : GibbsModel) (x : ℝ × ℝ) (h : ContDiffAt ℝ 2 M.G x) :
    MaxwellFromG M x := by
  have hS : (fun p : ℝ => M.S (x.1, p)) = (fun p : ℝ => -pderiv₁ M.G (x.1, p)) := by
    funext p; exact M.S_eq (x.1, p)
  have hV : (fun T : ℝ => M.V (T, x.2)) = (fun T : ℝ => pderiv₂ M.G (T, x.2)) := by
    funext T; exact M.V_eq (T, x.2)
  have h1 : deriv (fun p : ℝ => M.S (x.1, p)) x.2 = -partial₁₂ M.G x := by
    rw [hS, deriv_neg_fun]; rfl
  have h2 : deriv (fun T : ℝ => M.V (T, x.2)) x.1 = partial₂₁ M.G x := by
    rw [hV]; rfl
  unfold MaxwellFromG
  rw [h1, h2]
  simp only [partial₁₂_eq_partial₂₁ h]

/-! ### Generic exact-differential form -/

/-- For any potential with conjugate variables read off as its partial derivatives, the
    cross derivatives of the conjugate variables agree wherever the potential is `C²`. -/
theorem crossDerivatives_agree (M : ConjugatePair) (x : ℝ × ℝ) (h : ContDiffAt ℝ 2 M.Φ x) :
    CrossDerivativesAgree M x := by
  have hX : (fun b : ℝ => M.X (x.1, b)) = (fun b : ℝ => pderiv₁ M.Φ (x.1, b)) := by
    funext b; exact M.X_eq (x.1, b)
  have hY : (fun a : ℝ => M.Y (a, x.2)) = (fun a : ℝ => pderiv₂ M.Φ (a, x.2)) := by
    funext a; exact M.Y_eq (a, x.2)
  unfold CrossDerivativesAgree
  rw [hX, hY]
  exact partial₁₂_eq_partial₂₁ h

/-! ### Non-vacuity: an explicit smooth potential -/

private lemma deriv_mul_const (c : ℝ) (z : ℝ) : deriv (fun s : ℝ => s * c) z = c := by
  have h : HasDerivAt (fun s : ℝ => s * c) (1 * c) z := (hasDerivAt_id z).mul_const c
  rw [h.deriv]; ring

private lemma deriv_const_mul (c : ℝ) (z : ℝ) : deriv (fun t : ℝ => c * t) z = c := by
  have h : HasDerivAt (fun t : ℝ => c * t) (c * 1) z := (hasDerivAt_id z).const_mul c
  rw [h.deriv]; ring

private lemma deriv_id_real (z : ℝ) : deriv (fun s : ℝ => s) z = 1 := (hasDerivAt_id z).deriv

/-- For the bilinear potential `f(x₁, x₂) = x₁ x₂` both mixed second partial derivatives
    are `1`.  This is a genuine computation, not a definitional unfolding, and shows that
    the interchange theorem is not vacuous. -/
theorem partial₁₂_of_mul (x : ℝ × ℝ) : partial₁₂ (fun p : ℝ × ℝ => p.1 * p.2) x = 1 := by
  have hfun : (fun t : ℝ => pderiv₁ (fun p : ℝ × ℝ => p.1 * p.2) (x.1, t)) =
      (fun t : ℝ => t) := by
    funext t
    exact deriv_mul_const t x.1
  unfold partial₁₂
  rw [hfun, deriv_id_real]

/-- The other mixed second partial derivative of `f(x₁, x₂) = x₁ x₂` is also `1`. -/
theorem partial₂₁_of_mul (x : ℝ × ℝ) : partial₂₁ (fun p : ℝ × ℝ => p.1 * p.2) x = 1 := by
  have hfun : (fun s : ℝ => pderiv₂ (fun p : ℝ × ℝ => p.1 * p.2) (s, x.2)) =
      (fun s : ℝ => s) := by
    funext s
    exact deriv_const_mul s x.2
  unfold partial₂₁
  rw [hfun, deriv_id_real]

/-- The interchange theorem instantiated on `f(x₁, x₂) = x₁ x₂`: both sides equal `1`. -/
theorem mixedPartialsInterchange_of_mul (x : ℝ × ℝ) :
    MixedPartialsInterchange (fun p : ℝ × ℝ => p.1 * p.2) x := by
  unfold MixedPartialsInterchange
  rw [partial₁₂_of_mul, partial₂₁_of_mul]

/-! ### Necessity of the smoothness hypothesis: a singular potential

The classical example `f(x₁, x₂) = x₁ x₂ (x₁² − x₂²)/(x₁² + x₂²)` off the origin and `0` at
the origin has both mixed second partial derivatives at the origin, but they disagree.
Together with `not_contDiffAt_of_mixedPartialsFail` this shows that the `C²` hypothesis of
the interchange theorem cannot be dropped, which is the content of the last sentence of the
Theory Card. -/

/-- The singular potential of the classical counterexample. -/
def singularPotential (p : ℝ × ℝ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 = 0 then 0
  else p.1 * p.2 * (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)

private lemma sum_sq_ne_zero_right {s t : ℝ} (ht : t ≠ 0) : s ^ 2 + t ^ 2 ≠ 0 := by
  have hpos : 0 < s ^ 2 + t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero ht)
  exact ne_of_gt hpos

private lemma sum_sq_ne_zero_left {s t : ℝ} (hs : s ≠ 0) : s ^ 2 + t ^ 2 ≠ 0 := by
  have hpos : 0 < s ^ 2 + t ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg t)
  exact ne_of_gt hpos

private lemma singularPotential_slice {s t : ℝ} (ht : t ≠ 0) :
    singularPotential (s, t) = s * t * (s ^ 2 - t ^ 2) / (s ^ 2 + t ^ 2) := by
  unfold singularPotential
  simp [sum_sq_ne_zero_right ht]

private lemma singularPotential_slice' {s t : ℝ} (hs : s ≠ 0) :
    singularPotential (s, t) = s * t * (s ^ 2 - t ^ 2) / (s ^ 2 + t ^ 2) := by
  unfold singularPotential
  simp [sum_sq_ne_zero_left hs]

private lemma deriv_slice_first {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ => singularPotential (s, t)) 0 = -t := by
  have hfun : (fun s : ℝ => singularPotential (s, t)) =
      (fun s : ℝ => s * t * (s ^ 2 - t ^ 2) / (s ^ 2 + t ^ 2)) := by
    funext s; exact singularPotential_slice ht
  rw [hfun]
  have hN : HasDerivAt (fun s : ℝ => s * t * (s ^ 2 - t ^ 2)) (-t ^ 3) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * t) (1 * t) 0 := (hasDerivAt_id (0 : ℝ)).mul_const t
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 - t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).sub_const (t ^ 2)
    refine (h1.mul h2).congr_deriv ?_
    simp
    ring
  have hD : HasDerivAt (fun s : ℝ => s ^ 2 + t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).add_const (t ^ 2)
  have hQ : HasDerivAt (fun s : ℝ => s * t * (s ^ 2 - t ^ 2) / (s ^ 2 + t ^ 2)) (-t) 0 := by
    refine ((hN.div hD (sum_sq_ne_zero_right ht : (0 : ℝ) ^ 2 + t ^ 2 ≠ 0)).congr_deriv ?_)
    have hne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [hne]
    ring
  exact hQ.deriv

private lemma deriv_slice_second {s : ℝ} (hs : s ≠ 0) :
    deriv (fun t : ℝ => singularPotential (s, t)) 0 = s := by
  have hfun : (fun t : ℝ => singularPotential (s, t)) =
      (fun t : ℝ => s * t * (s ^ 2 - t ^ 2) / (s ^ 2 + t ^ 2)) := by
    funext t; exact singularPotential_slice' hs
  rw [hfun]
  have hN : HasDerivAt (fun t : ℝ => s * t * (s ^ 2 - t ^ 2)) (s ^ 3) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s * t) (s * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul s
    have h2 : HasDerivAt (fun t : ℝ => s ^ 2 - t ^ 2) (-((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_sub (s ^ 2)
    refine (h1.mul h2).congr_deriv ?_
    simp
    ring
  have hD : HasDerivAt (fun t : ℝ => s ^ 2 + t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_add (s ^ 2)
  have hQ : HasDerivAt (fun t : ℝ => s * t * (s ^ 2 - t ^ 2) / (s ^ 2 + t ^ 2)) s 0 := by
    refine ((hN.div hD (sum_sq_ne_zero_left hs : s ^ 2 + (0 : ℝ) ^ 2 ≠ 0)).congr_deriv ?_)
    have hne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    field_simp [hne]
    ring
  exact hQ.deriv

private lemma singularPotential_first_axis (s : ℝ) : singularPotential (s, 0) = 0 := by
  unfold singularPotential
  split_ifs with h
  · rfl
  · simp

private lemma singularPotential_second_axis (t : ℝ) : singularPotential (0, t) = 0 := by
  unfold singularPotential
  split_ifs with h
  · rfl
  · simp

/-- `∂f/∂x₁` of the singular potential along the second axis is `x₂ ↦ -x₂`. -/
private lemma pderiv₁_singularPotential_axis (t : ℝ) :
    pderiv₁ singularPotential (0, t) = -t := by
  by_cases ht : t = 0
  · subst ht
    unfold pderiv₁
    have hfun : (fun s : ℝ => singularPotential (s, 0)) = (fun _ : ℝ => (0 : ℝ)) := by
      funext s; exact singularPotential_first_axis s
    rw [hfun, deriv_const]
    simp
  · exact deriv_slice_first ht

/-- `∂f/∂x₂` of the singular potential along the first axis is `x₁ ↦ x₁`. -/
private lemma pderiv₂_singularPotential_axis (s : ℝ) :
    pderiv₂ singularPotential (s, 0) = s := by
  by_cases hs : s = 0
  · subst hs
    unfold pderiv₂
    have hfun : (fun t : ℝ => singularPotential (0, t)) = (fun _ : ℝ => (0 : ℝ)) := by
      funext t; exact singularPotential_second_axis t
    rw [hfun, deriv_const]
  · exact deriv_slice_second hs

/-- The first mixed second partial derivative of `singularPotential` at the origin is `-1`. -/
theorem partial₁₂_singularPotential : partial₁₂ singularPotential (0, 0) = -1 := by
  have hfun : (fun t : ℝ => pderiv₁ singularPotential ((0 : ℝ), t)) =
      (fun t : ℝ => -t) := by
    funext t; exact pderiv₁_singularPotential_axis t
  unfold partial₁₂
  rw [hfun]
  have h : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  rw [h.deriv]

/-- The second mixed second partial derivative of `singularPotential` at the origin is `1`. -/
theorem partial₂₁_singularPotential : partial₂₁ singularPotential (0, 0) = 1 := by
  have hfun : (fun s : ℝ => pderiv₂ singularPotential (s, (0 : ℝ))) =
      (fun s : ℝ => s) := by
    funext s; exact pderiv₂_singularPotential_axis s
  unfold partial₂₁
  rw [hfun, deriv_id_real]

/-- The singular potential has unequal mixed second partial derivatives at the origin,
    so the `C²` hypothesis of the interchange theorem is essential. -/
theorem mixedPartialsFail_singularPotential :
    MixedPartialsFail singularPotential (0, 0) := by
  unfold MixedPartialsFail
  rw [partial₁₂_singularPotential, partial₂₁_singularPotential]
  norm_num

/-- Consequently the singular potential is not `C²` at the origin. -/
theorem not_contDiffAt_singularPotential : ¬ ContDiffAt ℝ 2 singularPotential (0, 0) :=
  not_contDiffAt_of_mixedPartialsFail mixedPartialsFail_singularPotential

end MaxwellR
