/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), concrete checks on `ℓ²`.

  虚时基态投影：具体模型上的非平凡性检查.

  Everything in this file happens on the sequence space `ℓ²(ℕ; ℂ)` with the standard unit
  vectors `e_n` as eigenfunctions (`ChemLean.ITSP.Examples.e`):

  * `SN` — the nondegenerate ladder `E_n = n`;
  * `SD` — a twofold-degenerate ground level `E_0 = E_1 = 0`, `E_n = n` for `n ≥ 2`.

  Non-emptiness and non-triviality checks:

  * `SN_projection`, `SN_projection_of_orthonormal`, `SD_projection`,
    `SD_c011_degenerate_projection`, `SD_manifold_projection` — the primary theorem, its
    unpacked form and the degenerate theorems instantiated on concrete systems (their
    hypotheses are satisfiable);
  * `SN_initial_state` — the initial state of the trial state `(1, 1, 0, …)` is `ψ_0 + ψ_1`
    (`imaginaryTimeState_zero` evaluated);
  * `SN_normalizedState_c11_ne` — on `SN` the normalized state differs from `ψ_0` at every
    finite `τ ≥ 0`: the ground state is reached only in the limit;
  * `SN_amplitude_c11_one`, `SN_amplitudeRatio_c11`, `SN_amplitudeRatio_c11_zero`,
    `SN_amplitudeRatio_tendsto_zero` — the excited amplitude is `e^{-(1 - V) τ}`, the
    excited-to-ground amplitude ratio is exactly `e^{-τ}`, equals `1` at `τ = 0` and tends
    to `0`;
  * `SN_reference_energy_rescales`, `SN_reference_energy_keeps_normalized` — changing `V_ref`
    changes the unnormalized state but not the normalized projection;
  * `SD_not_tendsto` — counter-model showing the strict gap `E_0 < E_1` is necessary;
  * `SN_c01_not_tendsto`, `SD_cDelta2_not_tendsto` — counter-models showing that a nonzero
    ground component (`c_0 ≠ 0`) is necessary;
  * `SD_projection_limit_is_mixture` — in the degenerate case the limit is a mixture of the
    degenerate ground eigenfunctions, not a single eigenfunction;
  * `SD_starProjection_e0`, `SD_starProjection_e1`, `SD_starProjection_e2`,
    `SD_starProjection_mix`, `SD_starProjection_c111` — the orthogonal projection onto the
    ground-state manifold keeps the degenerate ground eigenfunctions `ψ_0`, `ψ_1` and kills
    the excited eigenfunction `ψ_2`;
  * `SD_c011_projection`, `SD_c011_not_tendsto_e0` — a trial state with vanishing amplitude
    `c_0 = 0` still projects onto the ground manifold through the degenerate eigenfunction
    `ψ_1`: its limit is `ψ_1`, not `ψ_0`.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter Topology
open scoped Classical

namespace ChemLean.ITSP

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

namespace Examples

/-! ### The sequence space `ℓ²(ℕ; ℂ)` -/

/-- The sequence space `ℓ²(ℕ; ℂ)`. -/
abbrev L2 := lp (fun _ : ℕ => ℂ) 2

/-- The standard unit vectors of `ℓ²`. -/
def e (n : ℕ) : L2 := lp.single 2 n 1

@[simp] theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single]

theorem inner_e (m n : ℕ) : ⟪e m, e n⟫ = if m = n then 1 else 0 := by
  rw [e, lp.inner_single_left, e, lp.coeFn_single, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

theorem inner_e_self (n : ℕ) : ⟪e n, e n⟫ = 1 := by simp

theorem inner_e_of_ne (m n : ℕ) (h : m ≠ n) : ⟪e m, e n⟫ = 0 := by simp [inner_e, h]

/-- The standard unit vectors form an orthonormal family. -/
theorem e_orthonormal : Orthonormal ℂ e :=
  ⟨norm_e, fun i j hij => inner_e_of_ne i j hij⟩

/-- An eigenfunction never vanishes. -/
theorem e_ne_zero (n : ℕ) : e n ≠ 0 := by
  intro h
  have hn := norm_e n
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- `unitVector (e n) = e n`. -/
theorem unitVector_e (n : ℕ) : unitVector (e n) = e n := by
  rw [unitVector, norm_e, inv_one, one_smul]

/-- Coordinates of a convergent expansion in the standard unit vectors:
`(∑' n, a n • e n) m = a m`. -/
theorem coord_tsum {a : ℕ → ℂ} (ha : Summable fun n => a n • e n) (m : ℕ) :
    (∑' n, a n • e n) m = a m := by
  have h1 : ⟪e m, ∑' n, a n • e n⟫ = a m := inner_tsum_smul e_orthonormal ha m
  have h2 : ⟪e m, ∑' n, a n • e n⟫ = (∑' n, a n • e n) m := by
    rw [e, lp.inner_single_left]
    simp [RCLike.inner_apply]
  rw [← h1, h2]

/-! ### Finitely supported coefficients -/

/-- A finitely supported coefficient sequence is normalizable. -/
theorem normalizable_of_finite {c : ℕ → ℂ} {s : Finset ℕ} (h : ∀ n, n ∉ s → c n = 0) :
    Normalizable c := by
  refine (hasSum_sum_of_ne_finset_zero (s := s) ?_).summable
  intro n hn
  rw [h n hn, norm_zero, zero_pow two_ne_zero]

/-- An eigenfunction expansion with finitely supported coefficients is a finite sum. -/
theorem tsum_smul_e_eq_sum {a : ℕ → ℂ} {s : Finset ℕ} (h : ∀ n, n ∉ s → a n = 0) :
    (∑' n, a n • e n) = ∑ n ∈ s, a n • e n :=
  tsum_eq_sum fun b hb => by rw [h b hb, zero_smul]

/-- The trial state concentrated on level `k`: `c = δ_k`. -/
def cDelta (k : ℕ) : ℕ → ℂ := fun n => if n = k then 1 else 0

theorem normalizable_cDelta (k : ℕ) : Normalizable (cDelta k) :=
  normalizable_of_finite (s := {k}) fun n hn => by
    simp only [Finset.mem_singleton] at hn
    simp [cDelta, hn]

theorem tsum_cDelta (k : ℕ) : ∑' n, cDelta k n • e n = e k := by
  rw [tsum_smul_e_eq_sum (s := {k}) ?_]
  · simp [cDelta]
  · intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [cDelta, hn]

/-- The ground component of the trial state concentrated on level `k` is `ψ_k` if `k` is a ground
level and `0` otherwise (for a system whose eigenfunctions are the standard unit vectors). -/
theorem groundComponent_cDelta (S : SpectralSystem L2) (hS : ∀ n, S.eigenfunction n = e n)
    (k : ℕ) :
    groundComponent S (cDelta k) = if S.isGroundLevel k then e k else 0 := by
  rw [groundComponent]
  simp only [hS]
  rw [tsum_smul_e_eq_sum (s := {k}) ?_]
  · by_cases hG : S.isGroundLevel k
    · simp [hG, cDelta]
    · simp [hG]
  · intro n hn
    simp only [Finset.mem_singleton] at hn
    by_cases hG : S.isGroundLevel n
    · simp [hG, cDelta, hn]
    · simp [hG]

theorem groundComponent_cDelta_of_ground (S : SpectralSystem L2) (hS : ∀ n, S.eigenfunction n = e n)
    {k : ℕ} (hG : S.isGroundLevel k) : groundComponent S (cDelta k) = e k := by
  rw [groundComponent_cDelta S hS k]
  simp [hG]

theorem groundComponent_cDelta_of_not_ground (S : SpectralSystem L2)
    (hS : ∀ n, S.eigenfunction n = e n) {k : ℕ} (hG : ¬ S.isGroundLevel k) :
    groundComponent S (cDelta k) = 0 := by
  rw [groundComponent_cDelta S hS k]
  simp [hG]

/-! ### Energy ladders on `ℓ²` -/

/-- The nondegenerate ladder `E_n = n`. -/
def ladderN : ℕ → ℝ := fun n => (n : ℝ)

/-- A twofold-degenerate ground level: `E_0 = E_1 = 0`, `E_n = n` for `n ≥ 2`. -/
def ladderD : ℕ → ℝ := fun n => if n < 2 then 0 else (n : ℝ)

theorem monotone_ladderN : Monotone ladderN := fun a b hab => by
  unfold ladderN
  exact mod_cast hab

theorem monotone_ladderD : Monotone ladderD := by
  intro a b hab
  dsimp [ladderD]
  split_ifs with ha hb
  · rfl
  · exact_mod_cast Nat.zero_le b
  · exfalso; omega
  · exact_mod_cast hab

/-- A spectral system on `ℓ²` whose eigenfunctions are the standard unit vectors. -/
def ofLadder (E : ℕ → ℝ) (hmono : Monotone E) : SpectralSystem L2 where
  energy := E
  ground_le := fun n => hmono (Nat.zero_le n)
  eigenfunction := e
  eigenfunction_norm := norm_e
  eigenfunction_orthogonal := fun m n hmn => inner_e_of_ne m n hmn

/-- The nondegenerate ladder `E_n = n` on `ℓ²`. -/
def SN : SpectralSystem L2 := ofLadder ladderN monotone_ladderN

/-- The twofold-degenerate ladder `E_0 = E_1 = 0`, `E_n = n` (`n ≥ 2`) on `ℓ²`. -/
def SD : SpectralSystem L2 := ofLadder ladderD monotone_ladderD

@[simp] theorem SN_energy (n : ℕ) : SN.energy n = (n : ℝ) := rfl

@[simp] theorem SN_eigenfunction (n : ℕ) : SN.eigenfunction n = e n := rfl

@[simp] theorem SD_eigenfunction (n : ℕ) : SD.eigenfunction n = e n := rfl

@[simp] theorem SD_energy (n : ℕ) : SD.energy n = if n < 2 then 0 else (n : ℝ) := rfl

theorem SN_isGroundLevel (n : ℕ) : SN.isGroundLevel n ↔ n = 0 := by
  simp [ChemLean.Kernel.SpectralModel.isGroundLevel, SN, ofLadder, ladderN, Nat.cast_eq_zero]

theorem SD_isGroundLevel (n : ℕ) : SD.isGroundLevel n ↔ n < 2 := by
  simp only [ChemLean.Kernel.SpectralModel.isGroundLevel, SD, ofLadder, ladderD]
  by_cases h : n < 2
  · simp [h]
  · have h2 : 2 ≤ n := by omega
    have hn : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two h2)
    simp [h, hn]

/-- The ground level of `SD` is degenerate: `ψ_1` is a ground eigenfunction distinct from `ψ_0`. -/
theorem SD_degenerate : ∃ n, n ≠ 0 ∧ SD.isGroundLevel n :=
  ⟨1, by omega, (SD_isGroundLevel 1).2 (by omega)⟩

/-! ### Trial states -/

/-- The trial state `c = (1, 1, 0, 0, …)`. -/
def c11 : ℕ → ℂ := fun n => if n < 2 then 1 else 0

/-- The trial state `c = (0, 1, 0, 0, …)`, with zero ground amplitude. -/
def c01 : ℕ → ℂ := fun n => if n = 1 then 1 else 0

/-- The trial state `c = (0, 1, 1, 0, 0, …)`: a degenerate ground eigenfunction plus an excited
one, with zero amplitude `c_0`. -/
def c011 : ℕ → ℂ := fun n => if n = 1 then 1 else if n = 2 then 1 else 0

@[simp] theorem c11_zero : c11 0 = 1 := rfl

@[simp] theorem c11_one : c11 1 = 1 := rfl

@[simp] theorem c01_zero : c01 0 = 0 := by simp [c01]

@[simp] theorem c01_one : c01 1 = 1 := by simp [c01]

@[simp] theorem c011_zero : c011 0 = 0 := by simp [c011]

theorem c11_of_two_le {n : ℕ} (h : 2 ≤ n) : c11 n = 0 := by
  simp [c11, Nat.not_lt.mpr h]

theorem normalizable_c11 : Normalizable c11 :=
  normalizable_of_finite (s := {0, 1}) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    exact c11_of_two_le (by omega)

theorem normalizable_c01 : Normalizable c01 :=
  normalizable_of_finite (s := {1}) fun n hn => by
    have h1 : n ≠ 1 := by simpa using hn
    simp [c01, h1]

theorem normalizable_c011 : Normalizable c011 :=
  normalizable_of_finite (s := {1, 2}) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    push Not at hn
    simp [c011, hn.1, hn.2]

theorem tsum_c011 : (∑' n, c011 n • e n) = e 1 + e 2 := by
  rw [tsum_smul_e_eq_sum (s := {1, 2}) ?_]
  · simp [c011]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    push Not at hn
    simp [c011, hn.1, hn.2]

/-- The initial state of the trial state `(1, 1, 0, …)`. -/
theorem tsum_c11 : (∑' n, c11 n • e n) = e 0 + e 1 := by
  rw [tsum_smul_e_eq_sum (s := {0, 1}) ?_]
  · simp [c11]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    push Not at hn
    have h2 : 2 ≤ n := by omega
    simp [c11_of_two_le h2]

/-! ### Elementary facts used by the counter-models -/

/-- A function eventually equal to a constant does not converge to a different value. -/
theorem not_tendsto_of_eventually_const {f : ℝ → L2} {a b : L2} (h : f =ᶠ[atTop] fun _ => a)
    (hab : a ≠ b) : ¬ Tendsto f atTop (𝓝 b) := fun ht =>
  hab (tendsto_nhds_unique (tendsto_const_nhds.congr' h.symm) ht)

theorem e_ne_e {m n : ℕ} (h : m ≠ n) : e m ≠ e n := by
  intro h0
  have h1 : ⟪e m, e n⟫ = 0 := inner_e_of_ne m n h
  rw [← h0, inner_e_self] at h1
  exact one_ne_zero h1

theorem norm_e_add_ne_zero (m n : ℕ) (h : m ≠ n) : e m + e n ≠ 0 := by
  intro h0
  have h1 : ⟪e m, e m + e n⟫ = 1 := by
    rw [inner_add_right, inner_e_self, inner_e_of_ne m n h, add_zero]
  rw [h0, inner_zero_right] at h1
  exact zero_ne_one h1

/-! ### A twofold-degenerate ground level: the necessity of the strict gap -/

/-- In the degenerate system the ground component of the trial state `(1, 1, 0, …)` is the
mixture `e_0 + e_1` of the two degenerate ground eigenfunctions. -/
theorem SD_groundComponent_c11 : groundComponent SD c11 = e 0 + e 1 := by
  rw [groundComponent]
  simp only [SD_eigenfunction]
  rw [tsum_smul_e_eq_sum (s := {0, 1}) ?_]
  · simp [SD_isGroundLevel]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    by_cases hG : SD.isGroundLevel n
    · have h2 : 2 ≤ n := by omega
      simp [hG, c11_of_two_le h2]
    · simp [hG]

/-- All excited amplitudes of the trial state `(1, 1, 0, …)` vanish in the degenerate system. -/
theorem SD_excitedState_c11 (τ : ℝ) : excitedState SD c11 τ = 0 := by
  rw [excitedState]
  simp only [SD_eigenfunction]
  rw [tsum_smul_e_eq_sum (s := {0, 1}) ?_]
  · simp [SD_isGroundLevel]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    by_cases hG : SD.isGroundLevel n
    · simp [hG]
    · have h2 : 2 ≤ n := by omega
      simp [hG, imaginaryTimeAmplitude, c11_of_two_le h2]

/-- Without a strict gap the normalized state is a fixed mixture of the degenerate ground
eigenfunctions for all `τ ≥ 0`. -/
theorem SD_normalizedState_c11 (V : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    normalizedState SD c11 V τ = unitVector (e 0 + e 1) := by
  rw [SD.normalizedState_eq V normalizable_c11 hτ, SD_excitedState_c11, SD_groundComponent_c11,
    add_zero]
  rfl

/-- The mixture carries a nonzero `e_1`-amplitude after normalization. -/
theorem SD_inner_unitVector : ⟪e 1, unitVector (e 0 + e 1)⟫ = ((‖e 0 + e 1‖⁻¹ : ℝ) : ℂ) := by
  rw [unitVector, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_add_right,
    inner_e_of_ne 1 0 (by simp), inner_e_self, zero_add, mul_one]
  rfl

theorem SD_unitVector_ne : unitVector (e 0 + e 1) ≠ e 0 := by
  intro h
  have h1 : ⟪e 1, unitVector (e 0 + e 1)⟫ = 0 := by rw [h, inner_e_of_ne 1 0 (by simp)]
  rw [SD_inner_unitVector] at h1
  exact (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (norm_ne_zero_iff.mpr (norm_e_add_ne_zero 0 1 (by simp))))) h1

/-- Counter-model for the strict gap: with `E_0 = E_1` the normalized state does not approach
`ψ_0`, so the hypothesis `E_0 < E_1` of `ChemLean.ITSP.ground_state_projection_limit` cannot be
dropped. -/
theorem SD_not_tendsto (V : ℝ) :
    ¬ Tendsto (fun τ => normalizedState SD c11 V τ) atTop (𝓝 (e 0)) :=
  not_tendsto_of_eventually_const
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hτ => SD_normalizedState_c11 V hτ)
    SD_unitVector_ne

/-! ### A vanishing ground amplitude: the necessity of `c_0 ≠ 0` -/

theorem SN_groundComponent_c01 : groundComponent SN c01 = 0 := by
  rw [SN.groundComponent_eq_smul fun n hn => (SN_isGroundLevel n).1 hn]
  simp

theorem SN_excitedState_c01 (τ : ℝ) :
    excitedState SN c01 τ = Complex.exp (-(1 : ℝ) * τ : ℝ) • e 1 := by
  rw [excitedState]
  simp only [SN_eigenfunction, SN_energy, Nat.cast_zero]
  have h1 : (∑' n, (if SN.isGroundLevel n then 0 else imaginaryTimeAmplitude SN c01 0 τ n) • e n)
      = ∑ n ∈ ({1} : Finset ℕ),
          (if SN.isGroundLevel n then 0 else imaginaryTimeAmplitude SN c01 0 τ n) • e n :=
    tsum_smul_e_eq_sum fun n hn => by
      simp only [Finset.mem_singleton] at hn
      by_cases hG : SN.isGroundLevel n
      · simp [hG]
      · simp [hG, imaginaryTimeAmplitude, c01, hn]
  rw [h1]
  simp [imaginaryTimeAmplitude, SN_isGroundLevel]

/-- With a zero ground amplitude the normalized state is the first excited eigenfunction at all
times `τ ≥ 0`. -/
theorem SN_normalizedState_c01 (V : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    normalizedState SN c01 V τ = e 1 := by
  rw [SN.normalizedState_eq V normalizable_c01 hτ, SN_groundComponent_c01, zero_add,
    SN_excitedState_c01, ← Complex.ofReal_exp,
    SpectralSystem.unitVector_coe_smul_of_pos (Real.exp_pos _)]
  exact unitVector_e 1

/-- Counter-model for `c_0 ≠ 0`: with a zero ground amplitude the normalized state never
approaches `ψ_0`. -/
theorem SN_c01_not_tendsto (V : ℝ) :
    ¬ Tendsto (fun τ => normalizedState SN c01 V τ) atTop (𝓝 (e 0)) :=
  not_tendsto_of_eventually_const
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hτ => SN_normalizedState_c01 V hτ)
    (e_ne_e (by simp))

/-- The degenerate analogue: a trial state concentrated on the excited level `E_2` has zero ground
component, and its normalized state is the excited eigenfunction `ψ_2` at all times `τ ≥ 0`. -/
theorem SD_excitedState_cDelta2 (τ : ℝ) :
    excitedState SD (cDelta 2) τ = Complex.exp (-(2 : ℝ) * τ : ℝ) • e 2 := by
  rw [excitedState]
  simp only [SD_eigenfunction]
  have h1 : (∑' n,
      (if SD.isGroundLevel n then 0 else imaginaryTimeAmplitude SD (cDelta 2) (SD.energy 0) τ n) •
        e n) =
      ∑ n ∈ ({2} : Finset ℕ),
        (if SD.isGroundLevel n then 0 else imaginaryTimeAmplitude SD (cDelta 2) (SD.energy 0) τ n) •
          e n :=
    tsum_smul_e_eq_sum fun n hn => by
      simp only [Finset.mem_singleton] at hn
      by_cases hG : SD.isGroundLevel n
      · simp [hG]
      · simp [hG, imaginaryTimeAmplitude, cDelta, hn]
  rw [h1]
  simp [imaginaryTimeAmplitude, SD_isGroundLevel, cDelta]

/-- With a vanishing ground component the normalized state is the excited eigenfunction `ψ_2` at
all times `τ ≥ 0`. -/
theorem SD_normalizedState_cDelta2 (V : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    normalizedState SD (cDelta 2) V τ = e 2 := by
  rw [SD.normalizedState_eq V (normalizable_cDelta 2) hτ,
    groundComponent_cDelta_of_not_ground SD (fun _ => rfl) (by simp [SD_isGroundLevel]), zero_add,
    SD_excitedState_cDelta2, ← Complex.ofReal_exp,
    SpectralSystem.unitVector_coe_smul_of_pos (Real.exp_pos _)]
  exact unitVector_e 2

/-- Counter-model for the nonzero ground component in the degenerate case: the normalized state
never approaches `ψ_0`. -/
theorem SD_cDelta2_not_tendsto (V : ℝ) :
    ¬ Tendsto (fun τ => normalizedState SD (cDelta 2) V τ) atTop (𝓝 (e 0)) :=
  not_tendsto_of_eventually_const
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hτ => SD_normalizedState_cDelta2 V hτ)
    (e_ne_e (by simp))

/-! ### The nondegenerate ladder: the theorem instantiated and its limit reached only
asymptotically -/

/-- The primary theorem on the nondegenerate ladder `E_n = n`: the trial state `(1, 1, 0, …)`
projects onto the ground state `ψ_0 = e_0`. -/
theorem SN_projection (V : ℝ) :
    Tendsto (fun τ => normalizedState SN c11 V τ) atTop (𝓝 (e 0)) := by
  have h := ground_state_projection_limit (S := SN) (c := c11) V normalizable_c11 (by simp)
    monotone_ladderN (by simp)
  simpa using h

/-- The unpacked form of the primary theorem on raw data: the ladder `n ↦ n`, the standard unit
vectors as a raw orthonormal family, and the normalized state written out as the card's
expansion. -/
theorem SN_projection_of_orthonormal (V : ℝ) :
    Tendsto (fun τ => unitVector (∑' n, (c11 n * Complex.exp (-(ladderN n - V) * τ : ℝ)) • e n))
      atTop (𝓝 (e 0)) := by
  have h := ground_state_projection_limit_of_orthonormal (E := ladderN) (ψ := e)
    (fun n => by simp [ladderN]) e_orthonormal V normalizable_c11 (by simp [c11_zero])
    monotone_ladderN (by simp [ladderN])
  have hlim : (c11 0 / (‖c11 0‖ : ℂ)) • e 0 = e 0 := by simp
  rw [hlim] at h
  exact h

/-- The initial state of the trial state `(1, 1, 0, …)` is `ψ_0 + ψ_1`: `imaginaryTimeState_zero`
evaluated (the expansion starts from the coefficients `c_n`, for every reference energy). -/
theorem SN_initial_state (V : ℝ) : imaginaryTimeState SN c11 V 0 = e 0 + e 1 := by
  rw [imaginaryTimeState_zero]
  simp only [SN_eigenfunction]
  rw [tsum_c11]

/-- The amplitude of the first excited level of the trial state `(1, 1, 0, …)` is
`c_1(τ) = e^{-(E_1 - V) τ}` with `E_1 = 1` (`amplitude_formula` evaluated). -/
theorem SN_amplitude_c11_one (V : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    amplitude SN c11 V τ 1 = Complex.exp (-((1 : ℝ) - V) * τ : ℝ) := by
  rw [amplitude_formula (S := SN) V normalizable_c11 hτ 1]
  simp

/-- The ground state is reached only asymptotically: at every finite `τ ≥ 0` the normalized
state still carries a nonzero amplitude of the first excited eigenfunction. -/
theorem SN_normalizedState_c11_ne (V : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    normalizedState SN c11 V τ ≠ e 0 := by
  show normalizedState SN c11 V τ ≠ SN.eigenfunction 0
  refine SN.ne_of_amplitude_ne (m := 1) (by simp) ?_
  have hamp : imaginaryTimeAmplitude SN c11 V τ 1 = Complex.exp (-(SN.energy 1 - V) * τ : ℝ) := by
    rw [imaginaryTimeAmplitude]
    simp
  rw [SN.inner_normalizedState, SN.amplitude_eq V normalizable_c11 hτ 1, hamp]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (SN.norm_imaginaryTimeState_pos V normalizable_c11 hτ (by simp)).ne')

/-- The excited-to-ground amplitude ratio of the trial state decays exactly like `e^{-τ}`. -/
theorem SN_amplitudeRatio_c11 (V : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    amplitudeRatio SN c11 V τ 1 = Complex.exp (-τ) := by
  rw [excited_amplitude_ratio_formula (S := SN) V normalizable_c11 hτ (by simp) 1]
  simp

/-- At `τ = 0` there is no suppression: the excited amplitude equals the ground amplitude. -/
theorem SN_amplitudeRatio_c11_zero (V : ℝ) : amplitudeRatio SN c11 V 0 1 = 1 := by
  rw [SN_amplitudeRatio_c11 V le_rfl]
  simp

/-- The excited-to-ground amplitude ratio decays to zero
(`excited_amplitude_ratio_tendsto_zero` instantiated on the first excited level). -/
theorem SN_amplitudeRatio_tendsto_zero (V : ℝ) :
    Tendsto (fun τ => amplitudeRatio SN c11 V τ 1) atTop (𝓝 0) :=
  excited_amplitude_ratio_tendsto_zero (S := SN) V normalizable_c11 (by simp) monotone_ladderN
    (by simp) one_pos

/-- Changing `V_ref` from `0` to `1` changes the unnormalized state for `τ > 0` … -/
theorem SN_reference_energy_rescales {τ : ℝ} (hτ : 0 < τ) :
    imaginaryTimeState SN c11 1 τ ≠ imaginaryTimeState SN c11 0 τ := by
  intro h
  have h0 : amplitude SN c11 1 τ 0 = amplitude SN c11 0 τ 0 := by simp only [amplitude, h]
  rw [SN.amplitude_eq 1 normalizable_c11 hτ.le 0, SN.amplitude_eq 0 normalizable_c11 hτ.le 0,
    imaginaryTimeAmplitude, imaginaryTimeAmplitude] at h0
  simp only [c11_zero, SN_energy, Nat.cast_zero, sub_zero, zero_sub, one_mul,
    ← Complex.ofReal_exp, Complex.ofReal_inj] at h0
  have h1 := Real.exp_injective h0
  nlinarith

/-- … but not the normalized projection. -/
theorem SN_reference_energy_keeps_normalized (τ : ℝ) :
    normalizedState SN c11 1 τ = normalizedState SN c11 0 τ :=
  reference_energy_independence SN τ

/-- On the nondegenerate ladder the rescaling factor is explicit: for `τ > 0` the state evolved
with `V_ref = 1` is `e^{τ}` times the state evolved with `V_ref = 0`. -/
theorem SN_reference_energy_rescaling_factor {τ : ℝ} (hτ : 0 ≤ τ) :
    imaginaryTimeState SN c11 1 τ = (Real.exp τ : ℂ) • imaginaryTimeState SN c11 0 τ := by
  have h := reference_energy_rescales (S := SN) (c := c11) (V := 1) (V' := 0) normalizable_c11
    hτ (τ := τ)
  rw [sub_zero, one_mul] at h
  exact h

/-! ### The degenerate theorem instantiated on a genuine mixture -/

/-- The trial state `c = (1, 1, 1, 0, 0, …)`. -/
def c111 : ℕ → ℂ := fun n => if n < 3 then 1 else 0

theorem normalizable_c111 : Normalizable c111 :=
  normalizable_of_finite (s := {0, 1, 2}) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have h3 : 3 ≤ n := by omega
    simp [c111, Nat.not_lt.mpr h3]

theorem SD_groundComponent_c111 : groundComponent SD c111 = e 0 + e 1 := by
  rw [groundComponent]
  simp only [SD_eigenfunction]
  rw [tsum_smul_e_eq_sum (s := {0, 1}) ?_]
  · simp [SD_isGroundLevel, c111]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    by_cases hG : SD.isGroundLevel n
    · have hg := (SD_isGroundLevel n).1 hG
      omega
    · simp [hG]

/-- The degenerate theorem instantiated: the normalized state converges to the normalized
projection of the trial state onto the twofold ground manifold, a mixture of the two
degenerate ground eigenfunctions. -/
theorem SD_projection (V : ℝ) :
    Tendsto (fun τ => normalizedState SD c111 V τ) atTop (𝓝 (unitVector (e 0 + e 1))) := by
  have h := degenerate_ground_projection_limit (S := SD) V normalizable_c111 monotone_ladderD
    SD_degenerate (by rw [SD_groundComponent_c111]; exact norm_e_add_ne_zero 0 1 (by simp))
  rw [imaginaryTimeState_zero, SD.starProjection_eq_groundComponent normalizable_c111,
    SD_groundComponent_c111] at h
  exact h

/-- The limit of the degenerate case is the mixture: it is neither degenerate ground
eigenfunction. -/
theorem SD_projection_limit_is_mixture :
    unitVector (e 0 + e 1) ≠ e 0 ∧ unitVector (e 0 + e 1) ≠ e 1 := by
  refine ⟨SD_unitVector_ne, ?_⟩
  intro h
  have h1 : ⟪e 0, unitVector (e 0 + e 1)⟫ = 0 := by rw [h, inner_e_of_ne 0 1 (by simp)]
  have h2 : ⟪e 0, unitVector (e 0 + e 1)⟫ = ((‖e 0 + e 1‖⁻¹ : ℝ) : ℂ) := by
    rw [unitVector, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_add_right,
      inner_e_self, inner_e_of_ne 0 1 (by simp), add_zero, mul_one]
    rfl
  rw [h2] at h1
  exact (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (norm_ne_zero_iff.mpr (norm_e_add_ne_zero 0 1 (by simp))))) h1

/-! ### The orthogonal projection onto the ground-state manifold -/

theorem tsum_cDelta_system (S : SpectralSystem L2) (hS : ∀ n, S.eigenfunction n = e n) (k : ℕ) :
    (∑' n, cDelta k n • S.eigenfunction n) = e k := by
  refine Eq.trans (tsum_congr fun n => ?_) (tsum_cDelta k)
  rw [hS n]

/-- The orthogonal projection onto the ground-state manifold of `SD` keeps the degenerate ground
eigenfunction `ψ_1` … -/
theorem SD_starProjection_e1 :
    (groundManifold SD).starProjection (e 1) = e 1 := by
  have h := SD.starProjection_eq_groundComponent (c := cDelta 1) (normalizable_cDelta 1)
  rw [groundComponent_cDelta_of_ground SD (fun _ => rfl) ((SD_isGroundLevel 1).2 (by omega)),
    tsum_cDelta_system SD (fun _ => rfl) 1] at h
  exact h

/-- … and kills the excited eigenfunction `ψ_2`. -/
theorem SD_starProjection_e2 :
    (groundManifold SD).starProjection (e 2) = 0 := by
  have h := SD.starProjection_eq_groundComponent (c := cDelta 2) (normalizable_cDelta 2)
  rw [groundComponent_cDelta_of_not_ground SD (fun _ => rfl) (by simp [SD_isGroundLevel]),
    tsum_cDelta_system SD (fun _ => rfl) 2] at h
  exact h

/-- The projection of the trial state `ψ_1 + ψ_2` is its ground part `ψ_1`. -/
theorem SD_starProjection_mix :
    (groundManifold SD).starProjection (e 1 + e 2) = e 1 := by
  rw [map_add, SD_starProjection_e1, SD_starProjection_e2, add_zero]

/-- The orthogonal projection keeps the ground eigenfunction `ψ_0` as well. -/
theorem SD_starProjection_e0 :
    (groundManifold SD).starProjection (e 0) = e 0 := by
  have h := SD.starProjection_eq_groundComponent (c := cDelta 0) (normalizable_cDelta 0)
  rw [groundComponent_cDelta_of_ground SD (fun _ => rfl) ((SD_isGroundLevel 0).2 (by omega)),
    tsum_cDelta_system SD (fun _ => rfl) 0] at h
  exact h

/-- The projection of the initial state `ψ_0 + ψ_1 + ψ_2` of the trial state `(1, 1, 1, 0, …)`
onto the ground-state manifold is its ground part `ψ_0 + ψ_1`: the excited component is removed. -/
theorem SD_starProjection_c111 :
    (groundManifold SD).starProjection (e 0 + e 1 + e 2) = e 0 + e 1 := by
  rw [map_add, map_add, SD_starProjection_e0, SD_starProjection_e1, SD_starProjection_e2, add_zero]

/-- `ground_manifold_projection_limit` instantiated: the normalized state converges to the
normalized orthogonal projection of the initial state onto the ground-state manifold. -/
theorem SD_manifold_projection (V : ℝ) :
    Tendsto (fun τ => normalizedState SD c111 V τ) atTop
      (𝓝 (unitVector ((groundManifold SD).starProjection (e 0 + e 1 + e 2)))) := by
  have h := ground_manifold_projection_limit (S := SD) V normalizable_c111 monotone_ladderD
    (by rw [SD_groundComponent_c111]; exact norm_e_add_ne_zero 0 1 (by simp))
  rw [imaginaryTimeState_zero, SD.starProjection_eq_groundComponent normalizable_c111,
    SD_groundComponent_c111] at h
  rw [SD_starProjection_c111]
  exact h

/-! ### A trial state with vanishing amplitude `c_0` in the degenerate system -/

/-- The ground component of the trial state `(0, 1, 1, 0, …)` is the degenerate ground
eigenfunction `ψ_1`. -/
theorem SD_groundComponent_c011 : groundComponent SD c011 = e 1 := by
  rw [groundComponent]
  simp only [SD_eigenfunction]
  rw [tsum_smul_e_eq_sum (s := {1, 2}) ?_]
  · simp [SD_isGroundLevel, c011]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    push Not at hn
    simp [c011, hn.1, hn.2]

/-- Its amplitude `c_0` vanishes, yet the normalized state converges to the ground eigenfunction
`ψ_1`: the condition of the degenerate theorem is a nonzero ground component, not `c_0 ≠ 0`. -/
theorem SD_c011_projection (V : ℝ) :
    Tendsto (fun τ => normalizedState SD c011 V τ) atTop (𝓝 (e 1)) := by
  have h := ground_component_projection_limit (S := SD) V normalizable_c011 monotone_ladderD
    (by rw [SD_groundComponent_c011]; exact e_ne_zero 1)
  rw [SD_groundComponent_c011] at h
  rw [← unitVector_e 1]
  exact h

/-- The same limit in the form of the degenerate theorem: the normalized orthogonal projection of
the initial state `ψ_1 + ψ_2` onto the ground-state manifold. -/
theorem SD_c011_degenerate_projection (V : ℝ) :
    Tendsto (fun τ => normalizedState SD c011 V τ) atTop
      (𝓝 ((groundManifold SD).starProjection (e 1 + e 2))) := by
  have h := degenerate_ground_projection_limit (S := SD) V normalizable_c011 monotone_ladderD
    SD_degenerate (by rw [SD_groundComponent_c011]; exact e_ne_zero 1)
  rw [imaginaryTimeState_zero, SD.starProjection_eq_groundComponent normalizable_c011,
    SD_groundComponent_c011] at h
  rw [SD_starProjection_mix, ← unitVector_e 1]
  exact h

/-- The limit is the degenerate ground eigenfunction `ψ_1`, not `ψ_0`. -/
theorem SD_c011_not_tendsto_e0 (V : ℝ) :
    ¬ Tendsto (fun τ => normalizedState SD c011 V τ) atTop (𝓝 (e 0)) := fun h =>
  e_ne_e (m := 1) (n := 0) (by omega) (tendsto_nhds_unique (SD_c011_projection V) h)

end Examples

end

end ChemLean.ITSP
