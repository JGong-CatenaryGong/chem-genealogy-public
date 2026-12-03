/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Proofs/Basic module: the algebraic and differential core.

  Contents / 内容:
  * `current_eq_smoluchowski` — the physical sum of the diffusive and drift
    currents equals the card's closed form
    $J(x)=-D[p'(x)+\beta p(x)V'(x)]$;
  * `zero_current_iff_of_differentiableAt` — pointwise form of the card's
    equivalence $J(x)=0\iff p'(x)+\beta p(x)V'(x)=0$;
  * `log_deriv` — the chain rule for $\log\circ p$,
    $\frac{d}{dx}\log p(x)=p'(x)/p(x)$ for $p(x)>0$;
  * `localDetailedBalance_iff_logBalance` — the zero-current condition is
    equivalent to the vanishing slope of $\log p+\beta V$;
  * `zero_current_iff_logBalance` — the card's current condition in
    log-density form;
  * `current_eq_negative_D_mul_density_mul_log_gradient` — the current written
    as $-D p$ times the gradient of $\log p+\beta V$;
  * `boltzmannDensity_pos`, `boltzmannDensity_differentiableAt`,
    `boltzmann_localDetailedBalance` — the Gibbs/Boltzmann-form density is a
    local solution of the detailed-balance condition.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Smoluchowski

/-! ### The closed form of the current / 电流的闭式 -/

/-- The total current, defined as the sum of the diffusive and drift fluxes,
equals the card's closed form
$$J(x) = -D\left[p'(x)+\beta p(x)V'(x)\right].$$
This is a genuine algebraic identity combining Fick's law and the drift
velocity $-D\beta V'(x)$; it is not a definitional unfolding. -/
theorem current_eq_smoluchowski (D β : ℝ) (p V : ℝ → ℝ) (x : ℝ) :
    current D β p V x = -D * (deriv p x + β * p x * deriv V x) := by
  unfold current diffusiveCurrent driftCurrent
  ring

/-! ### Zero current and local detailed balance / 零电流与局部细致平衡 -/

/-- **Pointwise equivalence.**  Under the card's hypotheses, the current at
`x` vanishes if and only if the local detailed-balance condition
$p'(x)+\beta p(x)V'(x)=0$ holds at `x`.

The algebraic content uses only $D\neq0$; the remaining card hypotheses are
carried explicitly in the signature so that the statement is the card's
setting.  They are used by the log-density restatement below. -/
theorem zero_current_iff_of_differentiableAt
    {D β : ℝ} {V p : ℝ → ℝ} {x : ℝ}
    (hD : D ≠ 0) (_hβ : 0 < β) (_hp_pos : ∀ y, 0 < p y)
    (_hV : DifferentiableAt ℝ V x) (_hp : DifferentiableAt ℝ p x) :
    current D β p V x = 0 ↔ localDetailedBalance β p V x := by
  rw [current_eq_smoluchowski]
  unfold localDetailedBalance
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hD)
  · intro h
    rw [h, mul_zero]

/-! ### Log-density form / 对数密度形式 -/

/-- The chain rule for the logarithm of a positive differentiable density:
$$\frac{d}{dx}\log p(x)=\frac{p'(x)}{p(x)}.$$ -/
theorem log_deriv
    {p : ℝ → ℝ} {x : ℝ} (hp_pos : ∀ y, 0 < p y)
    (hp : DifferentiableAt ℝ p x) :
    deriv (fun y => Real.log (p y)) x = deriv p x / p x := by
  have h : deriv (Real.log ∘ p) x = deriv Real.log (p x) * deriv p x :=
    deriv_comp x (Real.differentiableAt_log (ne_of_gt (hp_pos x))) hp
  rw [Real.deriv_log] at h
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h

/-- **Local detailed balance equals a zero log-density slope.**  For a positive
density, the condition $p'(x)+\beta p(x)V'(x)=0$ is equivalent to
$$\frac{d}{dx}\left[\log p(x)+\beta V(x)\right]=0.$$
This is the local detailed-balance condition expressed as the vanishing
gradient of the log-density plus the scaled potential. -/
theorem localDetailedBalance_iff_logBalance
    (β : ℝ) (p V : ℝ → ℝ) (x : ℝ)
    (hp_pos : ∀ y, 0 < p y) (hV : DifferentiableAt ℝ V x)
    (hp : DifferentiableAt ℝ p x) :
    localDetailedBalance β p V x ↔
      deriv (fun y => Real.log (p y) + β * V y) x = 0 := by
  have hlog : deriv (fun y => Real.log (p y)) x = deriv p x / p x :=
    log_deriv hp_pos hp
  have hlogdiff : DifferentiableAt ℝ (fun y => Real.log (p y)) x :=
    (Real.differentiableAt_log (ne_of_gt (hp_pos x))).comp x hp
  have hsum : deriv (fun y => Real.log (p y) + β * V y) x
      = deriv p x / p x + β * deriv V x := by
    change deriv ((fun y => Real.log (p y)) + (fun y => β * V y)) x
      = deriv p x / p x + β * deriv V x
    rw [deriv_add hlogdiff (hV.const_mul β), hlog, deriv_const_mul β hV]
  rw [localDetailedBalance, hsum]
  have hpne : p x ≠ 0 := ne_of_gt (hp_pos x)
  have hmul : (deriv p x / p x + β * deriv V x) * p x
      = deriv p x + β * p x * deriv V x := by
    field_simp
  constructor
  · intro h
    have hz : (deriv p x / p x + β * deriv V x) * p x = 0 := by
      rw [hmul, h]
    exact (mul_eq_zero.mp hz).resolve_right hpne
  · intro h
    have hz : (deriv p x / p x + β * deriv V x) * p x = 0 := by
      rw [h, zero_mul]
    rwa [hmul] at hz

/-- **Card statement in log-density form.**  The vanishing of the
Smoluchowski current at `x` is equivalent to
$$\frac{d}{dx}\left[\log p(x)+\beta V(x)\right]=0,$$
the local detailed-balance condition written as a zero log-density slope. -/
theorem zero_current_iff_logBalance
    {D β : ℝ} {V p : ℝ → ℝ} {x : ℝ}
    (hD : D ≠ 0) (_hβ : 0 < β) (hp_pos : ∀ y, 0 < p y)
    (hV : DifferentiableAt ℝ V x) (hp : DifferentiableAt ℝ p x) :
    current D β p V x = 0 ↔
      deriv (fun y => Real.log (p y) + β * V y) x = 0 := by
  rw [zero_current_iff_of_differentiableAt (D := D) (β := β) (V := V) (p := p)
      (x := x) hD _hβ hp_pos hV hp,
    localDetailedBalance_iff_logBalance β p V x hp_pos hV hp]

/-- The current as density times a log-density gradient:
$$J(x) = -D\,p(x)\left[\frac{p'(x)}{p(x)}+\beta V'(x)\right]
       = -D\,p(x)\frac{d}{dx}\left[\log p(x)+\beta V(x)\right]$$
for a positive density at `x`. -/
theorem current_eq_negative_D_mul_density_mul_log_gradient
    (D β : ℝ) (p V : ℝ → ℝ) (x : ℝ) (hpne : p x ≠ 0) :
    current D β p V x =
      -(D * p x) * (deriv p x / p x + β * deriv V x) := by
  rw [current_eq_smoluchowski]
  field_simp

/-! ### Boltzmann-form local witness / Boltzmann 形式局部见证 -/

/-- The Gibbs/Boltzmann-form density $\exp(-\beta V(x))$ is strictly positive
everywhere. -/
theorem boltzmannDensity_pos (β : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    0 < boltzmannDensity β V x :=
  Real.exp_pos _

/-- The Gibbs/Boltzmann-form density is differentiable wherever the potential
is differentiable. -/
theorem boltzmannDensity_differentiableAt
    {β : ℝ} {V : ℝ → ℝ} {x : ℝ} (hV : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (boltzmannDensity β V) x := by
  unfold boltzmannDensity
  exact Real.differentiableAt_exp.comp x ((hV.const_mul β).neg)

/-- The Gibbs/Boltzmann-form density satisfies the local detailed-balance
condition at every point where the potential is differentiable:
$$\frac{d}{dx}e^{-\beta V(x)}+\beta e^{-\beta V(x)}V'(x)=0.$$
This is a local witness only; it does not assert normalizability or global
stationarity. -/
theorem boltzmann_localDetailedBalance
    (β : ℝ) (V : ℝ → ℝ) (x : ℝ)
    (_hβ : 0 < β) (hV : DifferentiableAt ℝ V x) :
    localDetailedBalance β (boltzmannDensity β V) V x := by
  unfold localDetailedBalance boltzmannDensity
  have hinner : HasDerivAt (fun y => -(β * V y)) (-(β * deriv V x)) x :=
    (hV.hasDerivAt.const_mul β).neg
  have hexp : HasDerivAt (fun y => Real.exp (-(β * V y)))
      (Real.exp (-(β * V x)) * (-(β * deriv V x))) x := hinner.exp
  rw [hexp.deriv]
  ring

end Smoluchowski
