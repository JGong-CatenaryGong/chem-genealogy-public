/-
  TH-000110 — proofs: Euler's identity from homogeneity, the Gibbs free energy
  `G = Σ_i μ_i n_i`, and the Gibbs–Duhem equation along a differentiable path.

  证明模块：由一次齐次性得到 Euler 关系、Gibbs 自由能 `G = Σ μ n`，
  以及沿可微路径的 Gibbs–Duhem 方程。
-/
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace EulerGD

open ChemLean.Kernel
open Filter
open scoped BigOperators Topology

/-! ### Euler's identity -/

/-- Euler's identity: a degree-one homogeneous internal energy equals
`T S − p V + Σ_i μ_i n_i`, provided the derivative of `U` along the ray
`λ ↦ λ • x` at `λ = 1` is the Gibbs right-hand side (this is the chain rule
together with `T = ∂U/∂S`, `p = −∂U/∂V`, `μ_i = ∂U/∂n_i`).

  Euler 关系：一次齐次的内能等于 `T S − p V + Σ μ n`，其中沿射线
  `λ ↦ λ • x` 在 `λ = 1` 处的导数取 Gibbs 右端（即链式法则加上
  `T = ∂U/∂S`、`p = −∂U/∂V`、`μ_i = ∂U/∂n_i`）。 -/
theorem euler_identity {N : ℕ} {U : State N → ℝ} {T p : State N → ℝ}
    {mu : Fin N → State N → ℝ} (hhom : HomogeneousOne U)
    (hray : ∀ x, HasDerivAt (fun lam : ℝ => U (lam • x)) (eulerRHS T p mu x) 1)
    (x : State N) : U x = eulerRHS T p mu x := by
  have hev : (fun lam : ℝ => U (lam • x)) =ᶠ[𝓝 (1 : ℝ)] (fun lam : ℝ => lam * U x) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
    exact hhom lam hlam x
  have hlin : HasDerivAt (fun lam : ℝ => lam * U x) (U x) 1 := by
    have hm := (hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_const (1 : ℝ) (U x))
    have h2 : (fun lam : ℝ => lam * U x) = (id * fun _ : ℝ => U x) := by funext lam; rfl
    rw [h2]
    simpa using hm
  exact hlin.congr_of_eventuallyEq hev |>.unique (hray x)

/-- The Gibbs free energy of a homogeneous phase is the sum of chemical
potentials weighted by amounts: `G = Σ_i μ_i n_i`.  Uses the kernel's
`ThermodynamicPotentials` (`G = H − T S`, `H = U + P V`) so that the Euler
identity reduces `G` to the chemical-potential sum.

  均匀相的 Gibbs 自由能为化学势按物质的量加权之和：`G = Σ μ n`。
  复用 kernel 的 `ThermodynamicPotentials`（`G = H − T S`，`H = U + P V`），
  由 Euler 关系把 `G` 化为化学势之和。 -/
theorem gibbs_energy_equals_mu_sum (st : ThermoState) (hp : ThermodynamicPotentials st)
    (muSum : ℝ) (hEulerU : st.U = st.T * st.S - st.P * st.V + muSum) : st.G = muSum := by
  rw [hp.gibbs_def, hp.enthalpy_def]
  linarith

/-! ### Gibbs–Duhem -/

/-- Gibbs–Duhem equation along a differentiable path: if the Euler identity
holds at every time and the Gibbs relation gives the time derivative of `U`,
then `S Ṫ − V ṗ + Σ_i n_i μ̇_i = 0`.

  沿可微路径的 Gibbs–Duhem 方程：若 Euler 关系在每个时刻成立，且 Gibbs 关系
  给出 `U` 的时间导数，则 `S Ṫ − V ṗ + Σ n μ̇ = 0`。 -/
theorem gibbs_duhem {N : ℕ} {U T p S V : ℝ → ℝ} {mu n : Fin N → ℝ → ℝ} {t0 : ℝ}
    {Udot Tdot pdot Sdot Vdot : ℝ} {muDot nDot : Fin N → ℝ}
    (hEuler : ∀ t, U t = pathEulerRHS T p S V mu n t)
    (hU : HasDerivAt U Udot t0) (hT : HasDerivAt T Tdot t0) (hp : HasDerivAt p pdot t0)
    (hS : HasDerivAt S Sdot t0) (hV : HasDerivAt V Vdot t0)
    (hmu : ∀ i, HasDerivAt (mu i) (muDot i) t0)
    (hn : ∀ i, HasDerivAt (n i) (nDot i) t0)
    (hGibbs : Udot = T t0 * Sdot - p t0 * Vdot + ∑ i, mu i t0 * nDot i) :
    gibbsDuhemForm S V n Tdot pdot muDot t0 = 0 := by
  have hsum : HasDerivAt (fun t => ∑ i, mu i t * n i t)
      (∑ i, (muDot i * n i t0 + mu i t0 * nDot i)) t0 := by
    simpa using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hmu i).mul (hn i))
  have hR : HasDerivAt (pathEulerRHS T p S V mu n)
      (Tdot * S t0 + T t0 * Sdot - (pdot * V t0 + p t0 * Vdot) +
        ∑ i, (muDot i * n i t0 + mu i t0 * nDot i)) t0 :=
    ((hT.mul hS).sub (hp.mul hV)).add hsum
  have hR' : HasDerivAt U
      (Tdot * S t0 + T t0 * Sdot - (pdot * V t0 + p t0 * Vdot) +
        ∑ i, (muDot i * n i t0 + mu i t0 * nDot i)) t0 := by
    rw [funext hEuler]
    exact hR
  have heq := hU.unique hR'
  rw [heq] at hGibbs
  have hcomm : (∑ i, muDot i * n i t0) = ∑ i, n i t0 * muDot i :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [Finset.sum_add_distrib, hcomm] at hGibbs
  simp only [gibbsDuhemForm]
  linarith

/-- Gibbs–Duhem at constant temperature and pressure: `Σ_i n_i μ̇_i = 0`.

  恒温恒压下的 Gibbs–Duhem：`Σ n μ̇ = 0`。 -/
theorem gibbs_duhem_isothermal_isobaric {N : ℕ} {U T p S V : ℝ → ℝ}
    {mu n : Fin N → ℝ → ℝ} {t0 : ℝ} {Udot Tdot pdot Sdot Vdot : ℝ} {muDot nDot : Fin N → ℝ}
    (hEuler : ∀ t, U t = pathEulerRHS T p S V mu n t)
    (hU : HasDerivAt U Udot t0) (hT : HasDerivAt T Tdot t0) (hp : HasDerivAt p pdot t0)
    (hS : HasDerivAt S Sdot t0) (hV : HasDerivAt V Vdot t0)
    (hmu : ∀ i, HasDerivAt (mu i) (muDot i) t0)
    (hn : ∀ i, HasDerivAt (n i) (nDot i) t0)
    (hGibbs : Udot = T t0 * Sdot - p t0 * Vdot + ∑ i, mu i t0 * nDot i)
    (hT0 : Tdot = 0) (hp0 : pdot = 0) :
    ∑ i, n i t0 * muDot i = 0 := by
  have h := gibbs_duhem hEuler hU hT hp hS hV hmu hn hGibbs
  simp only [gibbsDuhemForm, hT0, hp0] at h
  linarith

/-! ### Nontriviality witnesses -/

/-- Linear model `U(S,V,n) = a S + b V + Σ_i c_i n_i`. -/
noncomputable def linU {N : ℕ} (a b : ℝ) (c : Fin N → ℝ) (x : State N) : ℝ :=
  a * entropy x + b * volume x + ∑ i, c i * amount i x

/-- The linear model is homogeneous of degree one. -/
theorem linU_homogeneous {N : ℕ} (a b : ℝ) (c : Fin N → ℝ) :
    HomogeneousOne (linU (N := N) a b c) := by
  intro lam hlam x
  obtain ⟨s, v, u⟩ := x
  simp only [linU, entropy, volume, amount, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ i, c i * (lam * u i)) = lam * ∑ i, c i * u i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1]
  ring

/-- For the linear model, `T = a`, `p = −b`, `μ_i = c_i` reproduces Euler's identity. -/
theorem linU_euler {N : ℕ} (a b : ℝ) (c : Fin N → ℝ) (x : State N) :
    linU a b c x = eulerRHS (fun _ => a) (fun _ => -b) (fun i _ => c i) x := by
  simp only [linU, eulerRHS, entropy, volume, amount]
  ring

/-- The Gibbs ray hypothesis is satisfiable: for the linear model the derivative
of `λ ↦ U(λ • x)` at `λ = 1` is exactly `T S − p V + Σ_i μ_i n_i`.  Combined with
`linU_homogeneous` this makes `euler_identity` non-vacuous.

  线性模型的 Gibbs 射线假设成立：`λ ↦ U(λ • x)` 在 `λ = 1` 处的导数正好是
  `T S − p V + Σ μ n`。与 `linU_homogeneous` 一起使 `euler_identity` 非空。 -/
theorem linU_ray {N : ℕ} (a b : ℝ) (c : Fin N → ℝ) (x : State N) :
    HasDerivAt (fun lam : ℝ => linU a b c (lam • x))
      (eulerRHS (fun _ => a) (fun _ => -b) (fun i _ => c i) x) 1 := by
  have hfun : (fun lam : ℝ => linU a b c (lam • x))
      =ᶠ[𝓝 (1 : ℝ)] (fun lam : ℝ => lam * linU a b c x) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
    exact linU_homogeneous a b c lam hlam x
  have hlin : HasDerivAt (fun lam : ℝ => lam * linU a b c x) (linU a b c x) 1 := by
    have hm := (hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_const (1 : ℝ) (linU a b c x))
    have h2 : (fun lam : ℝ => lam * linU a b c x) = (id * fun _ : ℝ => linU a b c x) := by
      funext lam; rfl
    rw [h2]
    simpa using hm
  have h := hlin.congr_of_eventuallyEq hfun
  simpa [linU_euler a b c x] using h

/-- End-to-end instantiation of Euler's identity for the linear model. -/
theorem linU_euler_end_to_end {N : ℕ} (a b : ℝ) (c : Fin N → ℝ) (x : State N) :
    linU a b c x = eulerRHS (fun _ => a) (fun _ => -b) (fun i _ => c i) x :=
  euler_identity (linU_homogeneous a b c) (linU_ray a b c) x

end EulerGD
