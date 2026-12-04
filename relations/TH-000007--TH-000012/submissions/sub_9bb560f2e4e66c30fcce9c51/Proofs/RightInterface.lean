/-
  INTERFACE COPY (right endpoint) — THEORY TH-000012, Smoluchowski Diffusion,
  version 3.

  Source of this copy:
  * accepted formalization submission: sub_a72a8db5e8bc191f7c7340c1
  * repository path: theories/TH-000012/v3/submissions/sub_a72a8db5e8bc191f7c7340c1
  * repo commit: 8e890be5b6ee3fe503ed82f1cb58f7140ba6dd24
  * accepted module name: `Theory` (manifest.module = Theory)
  * accepted primary declaration:
    `Smoluchowski.zero_current_iff_local_detailed_balance`

  Why a copy: the left endpoint TH-000007 also declares its artifact module
  as `Theory`, so the two accepted modules cannot be imported simultaneously
  into one module tree without a module-name clash. Relation discipline
  (v2, §3) permits a source-annotated interface copy instead of an import.
  The declarations below are copied verbatim from the accepted artifact,
  with the same names, namespaces, signatures and proofs.

  Copied declarations (union of the accepted `Definitions`, `Proofs.Basic`,
  `Proofs.Examples`, and `Statements` modules):
  * unit conventions: `diffusionConvention`, `inverseTemperatureConvention`,
    `potentialConvention`, `densityConvention`, `currentConvention`;
  * definitions: `diffusiveCurrent`, `driftCurrent`, `current`,
    `localDetailedBalance`, `boltzmannDensity`;
  * auxiliary theorems: `current_eq_smoluchowski`,
    `zero_current_iff_of_differentiableAt`, `log_deriv`,
    `localDetailedBalance_iff_logBalance`, `zero_current_iff_logBalance`,
    `current_eq_negative_D_mul_density_mul_log_gradient`,
    `boltzmannDensity_pos`, `boltzmannDensity_differentiableAt`,
    `boltzmann_localDetailedBalance`;
  * main theorems: `zero_current_iff_local_detailed_balance`,
    `zero_current_iff_log_balance`, `boltzmann_current_zero`;
  * concrete witnesses: `zeroCurrentWitness`, `nonzeroCurrentWitness`,
    `nonzeroCurrentWitness_ne_zero`, `nonzeroDetailedBalanceWitness`,
    `boltzmannCurrentWitness`.

  No proof text is modified.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Definitions module / 定义模块.

  Theory Card (statement_zh / 中文卡片陈述):
  设扩散系数 $D\neq 0$、$\beta>0$ 为逆温度，$V$ 为可微外势，$p>0$ 为可微概率密度。
  Smoluchowski 电流为 $J(x)=-D[p'(x)+\beta p(x)V'(x)]$。对每个 $x$，
  $J(x)=0$ 当且仅当 $p'(x)+\beta p(x)V'(x)=0$，即 $x$ 处的局部细致平衡条件。
  该结论是在可微性和 $D\neq0$ 假设下的一维局部恒等式，并不单独给出全局稳态分布
  或反应速率。

  Theory Card (statement_en):
  Let $D\neq0$ be the diffusion coefficient, $\beta>0$ the inverse thermal
  energy, $V$ a differentiable potential, and $p>0$ a differentiable
  probability density. The Smoluchowski current is
  $J(x)=-D[p'(x)+\beta p(x)V'(x)]$. For every $x$, $J(x)=0$ if and only if
  $p'(x)+\beta p(x)V'(x)=0$, which is the local detailed-balance condition at
  $x$. The result is a local one-dimensional identity under differentiability
  and nonzero-$D$ assumptions; it does not by itself give a global stationary
  distribution or a reaction rate.

  What this module fixes / 本模块固定的模型:
  * `diffusiveCurrent` — the diffusive part $-D\,p'(x)$ (Fick's law).
  * `driftCurrent` — the drift part $-D\,\beta\,p(x)V'(x)$, i.e. density times
    the drift velocity $-D\beta V'(x)$.
  * `current` — the total one-dimensional probability current, defined as the
    sum of the two physical fluxes; `Proofs.Basic.current_eq_smoluchowski`
    proves that it equals the card's closed form
    $-D[p'(x)+\beta p(x)V'(x)]$.
  * `localDetailedBalance` — the card's local condition
    $p'(x)+\beta p(x)V'(x)=0$ at the point $x$, as a proposition.
  * `boltzmannDensity` — the Gibbs/Boltzmann-form density
    $x\mapsto \exp(-\beta V(x))$, used only as a local witness that the
    detailed-balance condition is satisfiable.
  * The five `*Convention` values record the units and reference conventions
    using the shared kernel structure `ChemLean.Kernel.QuantityConvention`.

  Scope / 范围: everything is a pointwise one-dimensional statement about real
  functions on $\mathbb{R}$.  No global stationarity, normalization
  ($\int p=1$), reaction rate, or boundary condition is assumed or claimed;
  see `report.json` (`limitations`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Units` (which transitively provides
  `ChemLean.Kernel.Dimensions`).
-/

namespace Smoluchowski

open ChemLean.Kernel

/-! ### Unit and reference conventions / 单位与参考态约定 -/

/-- Unit convention for the diffusion coefficient: $D$ in $\mathrm{m^2\,s^{-1}}$
in coherent SI. -/
def diffusionConvention : QuantityConvention :=
  { symbol := "D"
    unit := "m^2/s"
    reference := "coherent SI; one-dimensional diffusion coefficient" }

/-- Unit convention for the inverse thermal energy: $\beta$ in $\mathrm{J^{-1}}$
in coherent SI. -/
def inverseTemperatureConvention : QuantityConvention :=
  { symbol := "β"
    unit := "1/J"
    reference := "inverse thermal energy β = 1/(k_B T), with k_B the Boltzmann constant" }

/-- Unit convention for the external potential: $V$ in joules per particle in
coherent SI. -/
def potentialConvention : QuantityConvention :=
  { symbol := "V"
    unit := "J"
    reference := "external potential energy per particle; arbitrary additive constant" }

/-- Unit convention for the one-dimensional probability density: $p$ in
$\mathrm{m^{-1}}$ in coherent SI. -/
def densityConvention : QuantityConvention :=
  { symbol := "p"
    unit := "1/m"
    reference := "one-dimensional probability density on R; normalization is not used locally" }

/-- Unit convention for the probability current: $J$ in $\mathrm{s^{-1}}$ in
coherent SI. -/
def currentConvention : QuantityConvention :=
  { symbol := "J"
    unit := "1/s"
    reference := "one-dimensional probability current J(x) = -D[p'(x) + β p(x) V'(x)]" }

/-! ### One-dimensional currents / 一维电流 -/

/-- The diffusive current at `x`, given by Fick's law
$$J_{\mathrm{diff}}(x) = -D\,p'(x).$$ -/
noncomputable def diffusiveCurrent (D : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D * deriv p x

/-- The drift current at `x`: the density times the drift velocity
$-D\beta V'(x)$,
$$J_{\mathrm{drift}}(x) = -D\,\beta\,p(x)\,V'(x).$$ -/
noncomputable def driftCurrent (D β : ℝ) (p V : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(D * β * p x * deriv V x)

/-- The total Smoluchowski probability current at `x`, defined as the sum of
the diffusive and drift fluxes.  `Proofs.Basic.current_eq_smoluchowski`
proves that this equals the card's closed form
$$J(x) = -D\left[p'(x) + \beta p(x)V'(x)\right].$$ -/
noncomputable def current (D β : ℝ) (p V : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffusiveCurrent D p x + driftCurrent D β p V x

/-- The local detailed-balance condition at `x`: the derivative of the density
plus $\beta$ times the density times the potential gradient vanishes,
$$p'(x) + \beta p(x)V'(x) = 0.$$ -/
def localDetailedBalance (β : ℝ) (p V : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv p x + β * p x * deriv V x = 0

/-! ### Boltzmann-form density / Boltzmann 形式密度 -/

/-- The Gibbs/Boltzmann-form density $x\mapsto \exp(-\beta V(x))$.  It is used
as an explicit local witness that the detailed-balance condition is
satisfiable; no normalizability or global stationarity is claimed. -/
noncomputable def boltzmannDensity (β : ℝ) (V : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-(β * V x))

end Smoluchowski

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

/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Proofs/Examples module: concrete non-triviality witnesses.

  These are checks on the card-level results, not new theory:
  * `zeroCurrentWitness` — with D=1, β=1, V=0, p=1, the current at x=0 is 0,
    so the zero-current side of the equivalence is satisfiable;
  * `nonzeroCurrentWitness` — with D=1, β=1, V=0, p=exp, the current at x=0
    is -1, so the condition is not vacuous: not every configuration has zero
    current;
  * `nonzeroDetailedBalanceWitness` — the same configuration violates the
    local detailed-balance condition;
  * `boltzmannCurrentWitness` — with β=1, V(y)=y, D=2, the Boltzmann-form
    density exp(-V) gives zero current at x=0, exhibiting the chain-rule
    local detailed-balance condition in a non-constant, non-trivial case.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace Smoluchowski

/-! ### Satisfiability of zero current / 零电流的可满足性 -/

/-- At $D=1$, $\beta=1$, $V\equiv0$, $p\equiv1$, the current at $x=0$
vanishes. -/
theorem zeroCurrentWitness :
    current 1 1 (fun _ => (1 : ℝ)) (fun _ => 0) 0 = 0 := by
  rw [current_eq_smoluchowski]
  simp

/-! ### Non-vacuity: a nonzero current / 非平凡性：非零电流 -/

/-- At $D=1$, $\beta=1$, $V\equiv0$, $p(y)=e^y$, the current at $x=0$ is
$-1$: the density gradient produces a nonzero diffusive flux. -/
theorem nonzeroCurrentWitness :
    current 1 1 Real.exp (fun _ => 0) 0 = -1 := by
  rw [current_eq_smoluchowski]
  simp [Real.deriv_exp]

/-- The same configuration has strictly nonzero current. -/
theorem nonzeroCurrentWitness_ne_zero :
    current 1 1 Real.exp (fun _ => 0) 0 ≠ 0 := by
  rw [nonzeroCurrentWitness]
  norm_num

/-- The same configuration violates the local detailed-balance condition:
$p'(0)+\beta p(0)V'(0)=1\neq0$. -/
theorem nonzeroDetailedBalanceWitness :
    ¬ localDetailedBalance 1 Real.exp (fun _ => 0) 0 := by
  unfold localDetailedBalance
  simp [Real.deriv_exp]

/-! ### Boltzmann-form witness / Boltzmann 形式见证 -/

/-- With $\beta=1$, $V(y)=y$, $D=2$, the Boltzmann-form density $e^{-y}$
satisfies the local detailed-balance condition at $x=0$, hence carries zero
current there. -/
theorem boltzmannCurrentWitness :
    current 2 1 (boltzmannDensity 1 (fun y => y)) (fun y => y) 0 = 0 := by
  rw [current_eq_smoluchowski, boltzmann_localDetailedBalance 1 (fun y => y) 0
    (by norm_num) (by fun_prop), mul_zero]

end Smoluchowski

/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Statements module: the reported results of the Theory Card, in the card's
  own notation / 陈述模块：以卡片自身的记号报告 Theory Card 的结果.

  Theory Card (statement_zh / 中文卡片陈述):
  设扩散系数 $D\neq 0$、$\beta>0$ 为逆温度，$V$ 为可微外势，$p>0$ 为可微概率密度。
  Smoluchowski 电流为 $J(x)=-D[p'(x)+\beta p(x)V'(x)]$。对每个 $x$，
  $J(x)=0$ 当且仅当 $p'(x)+\beta p(x)V'(x)=0$，即 $x$ 处的局部细致平衡条件。
  该结论是在可微性和 $D\neq0$ 假设下的一维局部恒等式，并不单独给出全局稳态分布
  或反应速率。

  Theory Card (statement_en):
  Let $D\neq0$ be the diffusion coefficient, $\beta>0$ the inverse thermal
  energy, $V$ a differentiable potential, and $p>0$ a differentiable
  probability density. The Smoluchowski current is
  $J(x)=-D[p'(x)+\beta p(x)V'(x)]$. For every $x$, $J(x)=0$ if and only if
  $p'(x)+\beta p(x)V'(x)=0$, which is the local detailed-balance condition at
  $x$. The result is a local one-dimensional identity under differentiability
  and nonzero-$D$ assumptions; it does not by itself give a global stationary
  distribution or a reaction rate.

  Mapping to Lean / 与 Lean 的对应:
  * "the Smoluchowski current is $J(x)=-D[p'(x)+\beta p(x)V'(x)]$" →
    `current`, with `current_eq_smoluchowski` proving that the physical sum of
    the diffusive and drift currents equals this closed form;
  * "for every $x$, $J(x)=0$ if and only if $p'(x)+\beta p(x)V'(x)=0$" →
    `zero_current_iff_local_detailed_balance` (primary result);
  * "which is the local detailed-balance condition at $x$" →
    `localDetailedBalance` (the proposition $p'(x)+\beta p(x)V'(x)=0$), with
    the log-density restatements `zero_current_iff_log_balance` and
    `current_eq_negative_D_mul_density_mul_log_gradient`;
  * the Gibbs/Boltzmann-form local witness → `boltzmann_current_zero`.

  Nothing beyond the declared one-dimensional local identity is asserted:
  normalization, boundary conditions, global stationarity and reaction rates
  are outside the formalized claim; see `report.json` (`limitations`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace Smoluchowski

/-! ### Primary card statement / 主要卡片陈述 -/

/-- **Card statement.**  Let $D\neq0$, $\beta>0$, let $V$ be differentiable,
and let $p>0$ be differentiable.  The Smoluchowski current at `x` vanishes if
and only if the local detailed-balance condition
$p'(x)+\beta p(x)V'(x)=0$ holds at `x`:
$$J(x)=0 \iff p'(x)+\beta p(x)V'(x)=0.$$

This is the card's local one-dimensional identity.  It is derived from the
closed form of the current and $D\neq0$; the differentiability and positivity
hypotheses are those stated in the card.  No global stationary distribution or
reaction rate is claimed. -/
theorem zero_current_iff_local_detailed_balance
    {D β : ℝ} {V p : ℝ → ℝ} {x : ℝ}
    (hD : D ≠ 0) (hβ : 0 < β) (hp_pos : ∀ y, 0 < p y)
    (hV : Differentiable ℝ V) (hp : Differentiable ℝ p) :
    current D β p V x = 0 ↔ localDetailedBalance β p V x :=
  zero_current_iff_of_differentiableAt (D := D) (β := β) (V := V) (p := p)
    (x := x) hD hβ hp_pos (hV x) (hp x)

/-! ### Log-density restatement / 对数密度重述 -/

/-- **Card statement in log-density form.**  Under the same hypotheses, the
vanishing of the current at `x` is equivalent to
$$\frac{d}{dx}\left[\log p(x)+\beta V(x)\right]=0.$$
This is the same local detailed-balance condition written as a zero
log-density slope; it is stated pointwise and therefore only needs
differentiability at `x`. -/
theorem zero_current_iff_log_balance
    {D β : ℝ} {V p : ℝ → ℝ} {x : ℝ}
    (hD : D ≠ 0) (hβ : 0 < β) (hp_pos : ∀ y, 0 < p y)
    (hV : DifferentiableAt ℝ V x) (hp : DifferentiableAt ℝ p x) :
    current D β p V x = 0 ↔
      deriv (fun y => Real.log (p y) + β * V y) x = 0 :=
  zero_current_iff_logBalance (D := D) (β := β) (V := V) (p := p)
    (x := x) hD hβ hp_pos hV hp

/-! ### Boltzmann-form local witness / Boltzmann 形式局部见证 -/

/-- **Zero current for the Boltzmann-form density.**  If $V$ is differentiable
everywhere and $D\neq0$, $\beta>0$, then the Gibbs/Boltzmann-form density
$p(x)=\exp(-\beta V(x))$ has vanishing Smoluchowski current at every `x`.

This is a local consistency witness for the card's equivalence.  It does not
assert that $p$ is normalizable or that it is a global stationary
distribution. -/
theorem boltzmann_current_zero
    {D β : ℝ} {V : ℝ → ℝ}
    (hD : D ≠ 0) (hβ : 0 < β) (hV : Differentiable ℝ V) (x : ℝ) :
    current D β (boltzmannDensity β V) V x = 0 := by
  refine (zero_current_iff_local_detailed_balance (D := D) (β := β) (V := V)
    (p := boltzmannDensity β V) (x := x) hD hβ ?_ hV ?_).2 ?_
  · exact fun y => boltzmannDensity_pos β V y
  · exact fun y => boltzmannDensity_differentiableAt (β := β) (V := V) (hV y)
  · exact boltzmann_localDetailedBalance β V x hβ (hV x)

end Smoluchowski
