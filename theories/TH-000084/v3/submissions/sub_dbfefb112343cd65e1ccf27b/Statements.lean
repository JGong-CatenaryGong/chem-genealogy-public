/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), card-facing results.

  虚时基态投影：主结果.

  All statements are phrased for a `ChemLean.ITSP.SpectralSystem S` (normalized, mutually
  orthogonal eigenfunctions `ψ_n` of `Ĥ`, energy ladder `E_n` of the kernel record
  `ChemLean.Kernel.SpectralModel`), a normalizable coefficient sequence `c` of the initial
  state and a constant reference energy `V` (`V_ref`).

  * Spectral expansion and evolution equation: `imaginaryTimeState_zero`,
    `imaginaryTimeState_eq_expansion`, `amplitude_formula`, `eigenfunction_eigen`,
    `imaginaryTimeState_solves_evolution` (and its unpacked form).
  * Projection (`E_0 < E_1 ≤ E_2 ≤ ⋯`, `c_0 ≠ 0`, normalizable `c`): the primary theorem
    `ground_state_projection_limit`, its unpacked form `ground_state_projection_limit_of_orthonormal`,
    the phase-free form `normalizedState_approaches_ground_state`, the decay of the excited
    amplitudes and the independence of the reference energy.
  * Degenerate ground level: `ground_component_projection_limit`,
    `ground_manifold_projection_limit`, `degenerate_ground_projection_limit`, and the
    phase-free form `ground_manifold_projection_approaches_ground_state`.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Proofs.Manifold
import Proofs.Dynamics

open Filter Topology
open scoped Classical

namespace ChemLean.ITSP

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The spectral expansion and the evolution equation -/

omit [CompleteSpace H] in
/-- `Ψ(0)` is the initial state `∑' n, c n • ψ_n`: the spectral expansion starts from the
expansion coefficients `c_n`. -/
theorem imaginaryTimeState_zero (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) :
    imaginaryTimeState S c V 0 = ∑' n, c n • S.eigenfunction n := by
  rw [imaginaryTimeState]
  refine tsum_congr fun n => ?_
  simp [imaginaryTimeAmplitude]

omit [CompleteSpace H] in
/-- The spectral expansion of the card, `Ψ(τ) = ∑_n c_n e^{-(E_n - V_ref) τ} ψ_n`: it is the
definition of the evolved state. -/
theorem imaginaryTimeState_eq_expansion (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) :
    imaginaryTimeState S c V τ =
      ∑' n, (c n * Complex.exp (-(S.energy n - V) * τ : ℝ)) • S.eigenfunction n :=
  rfl

/-- Expansion of the evolved state in the eigenfunctions: the amplitude of level `n` is
`c_n(τ) = c_n e^{-(E_n - V) τ}` (for `τ ≥ 0`). -/
theorem amplitude_formula (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) (n : ℕ) :
    amplitude S c V τ n = c n * Complex.exp (-(S.energy n - V) * τ : ℝ) :=
  S.amplitude_eq V hc hτ n

omit [CompleteSpace H] in
/-- The eigenfunctions are eigenfunctions of the Hamiltonian: `Ĥ ψ_n = E_n ψ_n`. -/
theorem eigenfunction_eigen (S : SpectralSystem H) (Ĥ : Hamiltonian S) (n : ℕ) :
    Ĥ.op (S.eigenfunction n) = S.energy n • S.eigenfunction n :=
  S.Hamiltonian_eigen Ĥ n

/-- The spectral expansion solves the imaginary-time evolution equation
`∂Ψ/∂τ = -(Ĥ - V_ref) Ψ`: `Ψ(τ) = ∑_n c_n e^{-(E_n - V_ref) τ} ψ_n` is differentiable at every
`τ > 0` with derivative `-(Ĥ Ψ(τ) - V_ref Ψ(τ))`. -/
theorem imaginaryTimeState_solves_evolution (S : SpectralSystem H) (Ĥ : Hamiltonian S)
    {c : ℕ → ℂ} (V : ℝ) (hc : Normalizable c) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (imaginaryTimeState S c V)
      (-(Ĥ.op (imaginaryTimeState S c V τ) - V • imaginaryTimeState S c V τ)) τ :=
  S.imaginaryTimeState_hasDerivAt Ĥ V hc hτ

/-- Unpacked form of `imaginaryTimeState_solves_evolution`: the only property of `Ĥ` that is
used is that `Ĥ` is linear and acts term by term on convergent eigenfunction expansions. -/
theorem imaginaryTimeState_solves_evolution_of_diagonal (S : SpectralSystem H)
    (op : H →ₗ[ℂ] H)
    (hdiag : ∀ (a : ℕ → ℂ), Summable (fun n => a n • S.eigenfunction n) →
      Summable (fun n => (S.energy n * a n) • S.eigenfunction n) →
      op (∑' n, a n • S.eigenfunction n) = ∑' n, (S.energy n * a n) • S.eigenfunction n)
    {c : ℕ → ℂ} (V : ℝ) (hc : Normalizable c) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (imaginaryTimeState S c V)
      (-(op (imaginaryTimeState S c V τ) - V • imaginaryTimeState S c V τ)) τ :=
  S.imaginaryTimeState_hasDerivAt ⟨op, hdiag⟩ V hc hτ

/-! ### The reference energy -/

/-- Changing the reference energy from `V'` to `V` multiplies the evolved state by the positive
factor `e^{(V - V') τ}` (the expansion converges for `τ ≥ 0`): it changes normalization only. -/
theorem reference_energy_rescales (S : SpectralSystem H) {c : ℕ → ℂ} {V V' : ℝ} {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) :
    imaginaryTimeState S c V τ =
      (Real.exp ((V - V') * τ) : ℂ) • imaginaryTimeState S c V' τ :=
  S.imaginaryTimeState_reference_energy τ (S.summable_imaginaryTimeState V' hc hτ)

/-- Changing the reference energy `V_ref` changes normalization only: the normalized
projection `Ψ(τ) / ‖Ψ(τ)‖` does not depend on `V_ref`. -/
theorem reference_energy_independence (S : SpectralSystem H) {c : ℕ → ℂ} {V V' : ℝ} (τ : ℝ) :
    normalizedState S c V τ = normalizedState S c V' τ :=
  S.normalizedState_reference_energy_independent τ

/-! ### Decay of the excited amplitudes -/

/-- Each excited amplitude relative to the ground amplitude is
`c_n(τ) / c_0(τ) = (c_n / c_0) e^{-(E_n - E_0) τ}`. -/
theorem excited_amplitude_ratio_formula (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) (hc0 : c 0 ≠ 0) (n : ℕ) :
    amplitudeRatio S c V τ n = (c n / c 0) * Complex.exp (-(S.energy n - S.energy 0) * τ : ℝ) :=
  S.amplitudeRatio_eq V hc hτ hc0 n

/-- Each excited amplitude relative to the ground amplitude decays to zero as `τ → ∞`. -/
theorem excited_amplitude_ratio_tendsto_zero (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ)
    (hc : Normalizable c) (hc0 : c 0 ≠ 0) (hladder : Monotone S.energy)
    (h01 : S.energy 0 < S.energy 1) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun τ => amplitudeRatio S c V τ n) atTop (𝓝 0) := by
  refine S.amplitudeRatio_tendsto_zero V hc hc0 ?_
  have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne'
  have hle := hladder h1
  linarith

/-! ### The nondegenerate ground state -/

/-- Nondegenerate ground state (`E_0 < E_1 ≤ E_2 ≤ ⋯`): if the initial state is normalizable and
its ground amplitude is nonzero, the normalized state `Ψ(τ) / ‖Ψ(τ)‖` approaches the ground
state as `τ → ∞` — more precisely it converges to the ground state with the phase of
`c_0`, `(c_0 / ‖c_0‖) • ψ_0`, a unit vector in the ground eigenspace. -/
theorem ground_state_projection_limit (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ)
    (hc : Normalizable c) (hc0 : c 0 ≠ 0) (hladder : Monotone S.energy)
    (h01 : S.energy 0 < S.energy 1) :
    Tendsto (fun τ => normalizedState S c V τ) atTop
      (𝓝 ((c 0 / (‖c 0‖ : ℂ)) • S.eigenfunction 0)) := by
  have hG : ∀ n, S.isGroundLevel n → n = 0 := fun n hn => by
    by_contra h
    exact S.not_isGroundLevel_of_ne_zero hladder h01 h hn
  obtain ⟨Δ, hΔ, hgap⟩ :=
    S.exists_ground_gap hladder ⟨1, S.not_isGroundLevel_of_ne_zero hladder h01 one_ne_zero⟩
  have hground : groundComponent S c = c 0 • S.eigenfunction 0 := S.groundComponent_eq_smul hG
  have hU : groundComponent S c ≠ 0 := by
    rw [hground]
    refine smul_ne_zero_iff.mpr ⟨hc0, ?_⟩
    have hn := S.eigenfunction_norm 0
    exact fun h => by simp [h] at hn
  rw [div_eq_mul_inv, mul_comm, ← S.unitVector_smul_eigenfunction, ← hground]
  exact S.normalizedState_tendsto_unitVector_groundComponent V hc hΔ hgap hU

/-- Unpacked form of the primary theorem: no `SpectralSystem` is assumed. Given a raw energy
ladder `E` with `E_0 ≤ E_n` and a raw orthonormal family `ψ`, the normalized state
`(∑_n c_n e^{-(E_n - V) τ} ψ_n) / ‖∑_n c_n e^{-(E_n - V) τ} ψ_n‖` converges to
`(c_0 / ‖c_0‖) • ψ_0` when `E_0 < E_1 ≤ E_2 ≤ ⋯`, `c_0 ≠ 0` and `c` is normalizable. -/
theorem ground_state_projection_limit_of_orthonormal
    {E : ℕ → ℝ} {ψ : ℕ → H} (hE : ∀ n, E 0 ≤ E n) (hψ : Orthonormal ℂ ψ)
    {c : ℕ → ℂ} (V : ℝ) (hc : Normalizable c) (hc0 : c 0 ≠ 0)
    (hladder : Monotone E) (h01 : E 0 < E 1) :
    Tendsto (fun τ => unitVector (∑' n, (c n * Complex.exp (-(E n - V) * τ : ℝ)) • ψ n)) atTop
      (𝓝 ((c 0 / (‖c 0‖ : ℂ)) • ψ 0)) := by
  have key := ground_state_projection_limit
    (S := SpectralSystem.mkOfOrthonormal E hE ψ hψ) V hc hc0 hladder h01
  simp only [SpectralSystem.normalizedState_eq_expansion, SpectralSystem.mkOfOrthonormal_energy,
    SpectralSystem.mkOfOrthonormal_eigenfunction] at key
  exact key

omit [CompleteSpace H] in
/-- `unitVector x = x / ‖x‖` is a unit vector when `x ≠ 0`. -/
theorem norm_unitVector {x : H} (hx : x ≠ 0) : ‖unitVector x‖ = 1 := by
  rw [unitVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Phase-free form of the primary theorem: the normalized state approaches a ground state, i.e.
a unit vector `ψ_0` with `Ĥ ψ_0 = E_0 ψ_0`. -/
theorem normalizedState_approaches_ground_state (S : SpectralSystem H) (Ĥ : Hamiltonian S)
    {c : ℕ → ℂ} (V : ℝ) (hc : Normalizable c) (hc0 : c 0 ≠ 0)
    (hladder : Monotone S.energy) (h01 : S.energy 0 < S.energy 1) :
    ∃ ψ₀ : H, ‖ψ₀‖ = 1 ∧ Ĥ.op ψ₀ = S.energy 0 • ψ₀ ∧
      Tendsto (fun τ => normalizedState S c V τ) atTop (𝓝 ψ₀) := by
  refine ⟨(c 0 / (‖c 0‖ : ℂ)) • S.eigenfunction 0, ?_, ?_,
    ground_state_projection_limit (S := S) V hc hc0 hladder h01⟩
  · rw [norm_smul, S.eigenfunction_norm 0, mul_one, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hc0), div_self (norm_ne_zero_iff.mpr hc0)]
  · rw [map_smul, S.Hamiltonian_eigen Ĥ 0]
    exact smul_comm _ _ _

/-! ### Degenerate ground levels: the projection onto the ground-state manifold -/

/-- Normalized projection limit, general form: if the ladder is nondecreasing, the initial state
is normalizable and its ground component is nonzero, the normalized state converges to the
normalized ground component `P_G Ψ(0) / ‖P_G Ψ(0)‖`. -/
theorem ground_component_projection_limit (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ)
    (hc : Normalizable c) (hladder : Monotone S.energy)
    (hU : groundComponent S c ≠ 0) :
    Tendsto (fun τ => normalizedState S c V τ) atTop (𝓝 (unitVector (groundComponent S c))) := by
  by_cases hex : ∃ n, ¬ S.isGroundLevel n
  · obtain ⟨Δ, hΔ, hgap⟩ := S.exists_ground_gap hladder hex
    exact S.normalizedState_tendsto_unitVector_groundComponent V hc hΔ hgap hU
  · have hall : ∀ n, S.isGroundLevel n := fun n => not_not.mp fun h => hex ⟨n, h⟩
    have hQ : ∀ τ, excitedState S c τ = 0 := by
      intro τ
      rw [excitedState]
      simp [hall]
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop (0 : ℝ)).mono fun τ hτ => by
      show unitVector (groundComponent S c) = normalizedState S c V τ
      rw [S.normalizedState_eq V hc hτ, hQ τ, add_zero]

/-- The limit is the projection onto the ground-state manifold: with a nondecreasing ladder, a
normalizable initial state and a nonzero ground component, the normalized state converges to the
normalized orthogonal projection of the initial state onto the closed ground-state manifold
(the closed span of the ground-level eigenfunctions). -/
theorem ground_manifold_projection_limit (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ)
    (hc : Normalizable c) (hladder : Monotone S.energy)
    (hU : groundComponent S c ≠ 0) :
    Tendsto (fun τ => normalizedState S c V τ) atTop
      (𝓝 (unitVector ((groundManifold S).starProjection (imaginaryTimeState S c V 0)))) := by
  rw [imaginaryTimeState_zero]
  rw [S.starProjection_eq_groundComponent hc]
  exact ground_component_projection_limit (S := S) V hc hladder hU

/-- Degenerate ground level: the limit is instead the normalized orthogonal projection of the
initial state onto the ground-state manifold (closed span of the degenerate ground
eigenfunctions). -/
theorem degenerate_ground_projection_limit (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ)
    (hc : Normalizable c) (hladder : Monotone S.energy)
    (_hdeg : ∃ n, n ≠ 0 ∧ S.isGroundLevel n) (hU : groundComponent S c ≠ 0) :
    Tendsto (fun τ => normalizedState S c V τ) atTop
      (𝓝 (unitVector ((groundManifold S).starProjection (imaginaryTimeState S c V 0)))) :=
  ground_manifold_projection_limit (S := S) V hc hladder hU

/-- The ground component is a ground eigenvector of every Hamiltonian: `Ĥ P_G Ψ(0) = E_0 P_G Ψ(0)`. -/
theorem Hamiltonian_groundComponent (S : SpectralSystem H) (Ĥ : Hamiltonian S) (c : ℕ → ℂ)
    (hc : Normalizable c) :
    Ĥ.op (groundComponent S c) = S.energy 0 • groundComponent S c := by
  have hsumG := S.summable_groundComponent hc
  have hscale : ∀ n, (S.energy n * if S.isGroundLevel n then c n else 0) • S.eigenfunction n =
      (S.energy 0 : ℂ) • ((if S.isGroundLevel n then c n else 0) • S.eigenfunction n) := by
    intro n
    split_ifs with h
    · have hE : S.energy n = S.energy 0 := h
      rw [← smul_smul, ← hE]
    · simp
  have hsmul := (hsumG.hasSum.const_smul (S.energy 0 : ℂ)).congr_fun fun n => hscale n
  refine Ĥ.diag _ hsumG hsmul.summable |>.trans ?_
  rw [groundComponent]
  exact hsmul.tsum_eq.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

/-- Phase-free form of the degenerate result: the normalized state approaches a ground state, i.e.
a unit vector `ψ_0` with `Ĥ ψ_0 = E_0 ψ_0`, namely the normalized projection of the initial state
onto the ground-state manifold. -/
theorem ground_manifold_projection_approaches_ground_state (S : SpectralSystem H)
    (Ĥ : Hamiltonian S) {c : ℕ → ℂ} (V : ℝ) (hc : Normalizable c)
    (hladder : Monotone S.energy) (hU : groundComponent S c ≠ 0) :
    ∃ ψ₀ : H, ‖ψ₀‖ = 1 ∧ Ĥ.op ψ₀ = S.energy 0 • ψ₀ ∧
      Tendsto (fun τ => normalizedState S c V τ) atTop (𝓝 ψ₀) := by
  refine ⟨unitVector (groundComponent S c), norm_unitVector hU, ?_,
    ground_component_projection_limit (S := S) V hc hladder hU⟩
  rw [unitVector, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
    Hamiltonian_groundComponent S Ĥ c hc]
  exact smul_comm _ _ _

end

end ChemLean.ITSP
