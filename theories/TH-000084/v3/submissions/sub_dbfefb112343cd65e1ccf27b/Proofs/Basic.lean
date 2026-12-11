/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), spectral identities of the imaginary-time evolution.

  虚时基态投影：虚时演化的谱恒等式.

  `ChemLean.ITSP.SpectralSystem.*`: the orthonormal-series lemmas of `Proofs/OrthoSeries.lean`
  for the eigenfunction family of a `SpectralSystem`, plus the basic identities of the
  imaginary-time evolution (convergence for `τ ≥ 0`, amplitudes, decay of the excited part,
  independence of the reference energy).

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.OrthoSeries
import Mathlib.Order.Filter.AtTopBot.Field

open Filter Topology
open scoped Classical

namespace ChemLean.ITSP

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace SpectralSystem

omit [CompleteSpace H] in
/-- The eigenfunctions `ψ_n` of a spectral system form an orthonormal family. -/
theorem orthonormal (S : SpectralSystem H) : Orthonormal ℂ S.eigenfunction := by
  constructor
  · exact S.eigenfunction_norm
  · intro i j hij
    simp [S.eigenfunction_orthogonal i j hij]

/-- Square-summable coefficients give a convergent eigenfunction expansion. -/
theorem summable_smul (S : SpectralSystem H) {a : ℕ → ℂ}
    (h : Summable fun n => ‖a n‖ ^ 2) :
    Summable fun n => a n • S.eigenfunction n :=
  summable_smul_of_orthonormal_sq_summable S.orthonormal h

/-- Square-summability of the coefficients of a convergent eigenfunction expansion. -/
theorem sq_summable_of_summable_smul (S : SpectralSystem H) {a : ℕ → ℂ}
    (h : Summable fun n => a n • S.eigenfunction n) :
    Summable fun n => ‖a n‖ ^ 2 :=
  sq_summable_of_orthonormal_summable_smul S.orthonormal h

/-- Parseval identity for a convergent eigenfunction expansion. -/
theorem norm_sq_smul (S : SpectralSystem H) {a : ℕ → ℂ}
    (h : Summable fun n => a n • S.eigenfunction n) :
    ‖∑' n, a n • S.eigenfunction n‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 :=
  norm_tsum_smul_sq S.orthonormal h

omit [CompleteSpace H] in
/-- Expansion coefficients of a convergent eigenfunction expansion. -/
theorem inner_smul (S : SpectralSystem H) {a : ℕ → ℂ}
    (h : Summable fun n => a n • S.eigenfunction n) (m : ℕ) :
    ⟪S.eigenfunction m, ∑' n, a n • S.eigenfunction n⟫ = a m :=
  inner_tsum_smul S.orthonormal h m

/-- Upper bound for the squared norm of a convergent eigenfunction expansion. -/
theorem norm_sq_smul_le (S : SpectralSystem H) {a : ℕ → ℂ} {b : ℕ → ℝ}
    (h : Summable fun n => a n • S.eigenfunction n) (hb : Summable b)
    (hle : ∀ n, ‖a n‖ ^ 2 ≤ b n) :
    ‖∑' n, a n • S.eigenfunction n‖ ^ 2 ≤ ∑' n, b n :=
  norm_tsum_smul_sq_le S.orthonormal h hb hle

omit [CompleteSpace H] in
/-- Squared norm of an amplitude `c_n e^{-(E_n - V) τ}`. -/
theorem norm_sq_imaginaryTimeAmplitude (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) (n : ℕ) :
    ‖imaginaryTimeAmplitude S c V τ n‖ ^ 2 = ‖c n‖ ^ 2 * Real.exp (-(S.energy n - V) * τ) ^ 2 := by
  rw [imaginaryTimeAmplitude, Complex.norm_mul, Complex.norm_exp_ofReal, mul_pow]

/-- The evolved state is a convergent eigenfunction expansion for `τ ≥ 0`. -/
theorem summable_imaginaryTimeState (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) :
    Summable fun n => imaginaryTimeAmplitude S c V τ n • S.eigenfunction n := by
  have hmono : ∀ n, -(S.energy n - V) * τ ≤ (V - S.energy 0) * τ := by
    intro n
    nlinarith [S.ground_le n]
  have bound : ∀ n, ‖imaginaryTimeAmplitude S c V τ n‖ ^ 2 ≤
      Real.exp (2 * ((V - S.energy 0) * τ)) * ‖c n‖ ^ 2 := by
    intro n
    rw [norm_sq_imaginaryTimeAmplitude, exp_sq,
      mul_comm (Real.exp (2 * ((V - S.energy 0) * τ))) (‖c n‖ ^ 2)]
    gcongr
    nlinarith [S.ground_le n]
  refine S.summable_smul (Summable.of_nonneg_of_le (fun n => sq_nonneg _) bound ?_)
  exact Summable.mul_left _ hc

omit [CompleteSpace H] in
/-- Amplitudes never vanish when the initial amplitude does not. -/
theorem imaginaryTimeAmplitude_ne_zero {S : SpectralSystem H} {c : ℕ → ℂ} {V : ℝ} {τ : ℝ}
    {n : ℕ} (hc : c n ≠ 0) : imaginaryTimeAmplitude S c V τ n ≠ 0 := by
  rw [imaginaryTimeAmplitude, mul_ne_zero_iff]
  exact ⟨hc, Complex.exp_ne_zero _⟩

/-- Amplitude of level `n` in the evolved state, for `τ ≥ 0`. -/
theorem amplitude_eq (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) (n : ℕ) :
    amplitude S c V τ n = imaginaryTimeAmplitude S c V τ n :=
  S.inner_smul (S.summable_imaginaryTimeState V hc hτ) n

/-- Squared norm of the evolved state, for `τ ≥ 0`. -/
theorem norm_sq_imaginaryTimeState (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) :
    ‖imaginaryTimeState S c V τ‖ ^ 2 =
      ∑' n, ‖c n‖ ^ 2 * Real.exp (-(S.energy n - V) * τ) ^ 2 := by
  rw [imaginaryTimeState, S.norm_sq_smul (S.summable_imaginaryTimeState V hc hτ)]
  exact tsum_congr fun n => S.norm_sq_imaginaryTimeAmplitude c V τ n

omit [CompleteSpace H] in
/-- Ground levels carry zero gap to the ground energy. -/
theorem sub_ground_nonneg (S : SpectralSystem H) (n : ℕ) : 0 ≤ S.energy n - S.energy 0 :=
  sub_nonneg.mpr (S.ground_le n)

omit [CompleteSpace H] in
/-- Squared norm of an excited coefficient is at most `‖c_n‖²` for `τ ≥ 0`. -/
theorem norm_sq_excitedCoefficient_le (S : SpectralSystem H) {c : ℕ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (n : ℕ) :
    ‖if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n‖ ^ 2 ≤
      ‖c n‖ ^ 2 := by
  split_ifs with h
  · simp
  · rw [norm_sq_imaginaryTimeAmplitude]
    have hle : Real.exp (-(S.energy n - S.energy 0) * τ) ^ 2 ≤ 1 := by
      rw [exp_sq, Real.exp_le_one_iff]
      have hprod := mul_nonneg (S.sub_ground_nonneg n) hτ
      nlinarith
    calc ‖c n‖ ^ 2 * Real.exp (-(S.energy n - S.energy 0) * τ) ^ 2 ≤ ‖c n‖ ^ 2 * 1 := by
          gcongr
      _ = ‖c n‖ ^ 2 := by ring

/-- The excited part is a convergent eigenfunction expansion for `τ ≥ 0`. -/
theorem summable_excitedState (S : SpectralSystem H) {c : ℕ → ℂ} {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) :
    Summable fun n =>
      (if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n) •
        S.eigenfunction n :=
  S.summable_smul
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (S.norm_sq_excitedCoefficient_le hτ) hc)

/-- The ground component is a convergent eigenfunction expansion. -/
theorem summable_groundComponent (S : SpectralSystem H) {c : ℕ → ℂ} (hc : Normalizable c) :
    Summable fun n => (if S.isGroundLevel n then c n else 0) • S.eigenfunction n := by
  refine S.summable_smul (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ hc)
  intro n
  split_ifs with h
  · exact le_rfl
  · simp

/-- Bound for the excited part when every excited level lies at least `Δ` above the ground
level. -/
theorem norm_sq_excitedState_le (S : SpectralSystem H) {c : ℕ → ℂ} {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) {Δ : ℝ}
    (hgap : ∀ n, ¬ S.isGroundLevel n → Δ ≤ S.energy n - S.energy 0) :
    ‖excitedState S c τ‖ ^ 2 ≤ (∑' n, ‖c n‖ ^ 2) * Real.exp (-((2 * Δ) * τ)) := by
  have hsumE := S.summable_excitedState hc hτ
  have hsumsq : Summable fun n =>
      ‖if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (S.norm_sq_excitedCoefficient_le hτ) hc
  rw [excitedState]
  have step : (∑' n, ‖if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n‖ ^ 2)
      ≤ ∑' n, ‖c n‖ ^ 2 * Real.exp (-((2 * Δ) * τ)) := by
    refine Summable.tsum_le_tsum ?_ hsumsq (Summable.mul_right _ hc)
    intro n
    split_ifs with h
    · simp only [norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [norm_sq_imaginaryTimeAmplitude]
      have hexp : Real.exp (-(S.energy n - S.energy 0) * τ) ^ 2 ≤ Real.exp (-((2 * Δ) * τ)) := by
        rw [exp_sq]
        refine Real.exp_le_exp_of_le ?_
        nlinarith [mul_le_mul_of_nonneg_right (hgap n h) hτ]
      exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  calc ‖∑' n, (if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n) •
          S.eigenfunction n‖ ^ 2
      = ∑' n, ‖if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n‖ ^ 2 :=
        S.norm_sq_smul hsumE
    _ ≤ ∑' n, ‖c n‖ ^ 2 * Real.exp (-((2 * Δ) * τ)) := step
    _ = (∑' n, ‖c n‖ ^ 2) * Real.exp (-((2 * Δ) * τ)) := tsum_mul_right



/-- The excited part of the evolved state decays to zero when every excited level lies at
least `Δ > 0` above the ground level. -/
theorem excitedState_tendsto_zero (S : SpectralSystem H) {c : ℕ → ℂ} (hc : Normalizable c)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ n, ¬ S.isGroundLevel n → Δ ≤ S.energy n - S.energy 0) :
    Tendsto (excitedState S c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hid : Tendsto id (atTop : Filter ℝ) atTop := tendsto_id
  have hexp : Tendsto (fun τ : ℝ => Real.exp (-((2 * Δ) * τ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hid.const_mul_atTop (mul_pos two_pos hΔ))
  have hs : Tendsto (fun τ : ℝ =>
      Real.sqrt ((∑' n, ‖c n‖ ^ 2) * Real.exp (-((2 * Δ) * τ)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ => (∑' n, ‖c n‖ ^ 2) * Real.exp (-((2 * Δ) * τ))) atTop
        (𝓝 ((∑' n, ‖c n‖ ^ 2) * 0)) := tendsto_const_nhds.mul hexp
    have h1 : Tendsto (fun τ : ℝ =>
        Real.sqrt ((∑' n, ‖c n‖ ^ 2) * Real.exp (-((2 * Δ) * τ)))) atTop
        (𝓝 (Real.sqrt ((∑' n, ‖c n‖ ^ 2) * 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h0
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · exact Eventually.of_forall fun τ => norm_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    calc ‖excitedState S c τ‖ = Real.sqrt (‖excitedState S c τ‖ ^ 2) := by
          rw [pow_two, Real.sqrt_mul_self (norm_nonneg _)]
      _ ≤ Real.sqrt ((∑' n, ‖c n‖ ^ 2) * Real.exp (-((2 * Δ) * τ))) :=
          Real.sqrt_le_sqrt (S.norm_sq_excitedState_le hc hτ hgap)

/-- The state with the ground amplitude factored out converges to the ground component. -/
theorem tendsto_groundComponent_add_excitedState (S : SpectralSystem H) {c : ℕ → ℂ}
    (hc : Normalizable c) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ n, ¬ S.isGroundLevel n → Δ ≤ S.energy n - S.energy 0) :
    Tendsto (fun τ => groundComponent S c + excitedState S c τ) atTop
      (𝓝 (groundComponent S c)) := by
  simpa using (tendsto_const_nhds (x := groundComponent S c)).add
    (S.excitedState_tendsto_zero hc hΔ hgap)

/-- For `τ ≥ 0`, the evolved state is `e^{(V - E_0) τ}` times (ground component + excited
part). -/
theorem imaginaryTimeState_eq (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) :
    imaginaryTimeState S c V τ =
      (Real.exp ((V - S.energy 0) * τ) : ℂ) • (groundComponent S c + excitedState S c τ) := by
  have hsumG := S.summable_groundComponent hc
  have hsumE := S.summable_excitedState hc hτ
  have key : ∀ n : ℕ,
      (Real.exp ((V - S.energy 0) * τ) : ℂ) * (if S.isGroundLevel n then c n else 0) +
        (Real.exp ((V - S.energy 0) * τ) : ℂ) *
          (if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n) =
        imaginaryTimeAmplitude S c V τ n := by
    intro n
    have hk : (Real.exp ((V - S.energy 0) * τ) : ℂ) = Complex.exp ((V - S.energy 0) * τ : ℝ) :=
      Complex.ofReal_exp _
    rw [hk]
    split_ifs with h
    · have hE : S.energy n = S.energy 0 := h
      have hx : (V - S.energy 0) * τ = -(S.energy n - V) * τ := by rw [← hE]; ring
      rw [mul_zero, add_zero, hx, imaginaryTimeAmplitude, mul_comm]
    · have hx : (V - S.energy 0) * τ + -(S.energy n - S.energy 0) * τ
          = -(S.energy n - V) * τ := by ring
      rw [mul_zero, zero_add, imaginaryTimeAmplitude, mul_left_comm, ← Complex.exp_add,
        ← Complex.ofReal_add, hx, imaginaryTimeAmplitude]
  have hsum : HasSum
      (fun n : ℕ => (Real.exp ((V - S.energy 0) * τ) : ℂ) •
          ((if S.isGroundLevel n then c n else 0) • S.eigenfunction n) +
        (Real.exp ((V - S.energy 0) * τ) : ℂ) •
          ((if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n) •
            S.eigenfunction n))
      ((Real.exp ((V - S.energy 0) * τ) : ℂ) •
          (∑' n, (if S.isGroundLevel n then c n else 0) • S.eigenfunction n) +
        (Real.exp ((V - S.energy 0) * τ) : ℂ) •
          (∑' n, (if S.isGroundLevel n then 0 else imaginaryTimeAmplitude S c (S.energy 0) τ n) •
            S.eigenfunction n)) :=
    (hsumG.hasSum.const_smul _).add (hsumE.hasSum.const_smul _)
  rw [groundComponent, excitedState, smul_add, ← hsum.tsum_eq, imaginaryTimeState]
  refine tsum_congr fun n => ?_
  rw [smul_smul, smul_smul, ← add_smul, key n]

omit [CompleteSpace H] in
/-- Normalization is continuous away from the origin. -/
theorem tendsto_unitVector {f : ℝ → H} {U : H} (hU : U ≠ 0) (h : Tendsto f atTop (𝓝 U)) :
    Tendsto (fun τ => unitVector (f τ)) atTop (𝓝 (unitVector U)) := by
  have hne : ‖U‖ ≠ 0 := by simpa using hU
  have hcont : ContinuousAt (fun x : H => (‖x‖⁻¹) • x) U :=
    ((continuousAt_inv₀ hne).comp' continuous_norm.continuousAt).smul continuousAt_id
  exact hcont.tendsto.comp h

omit [CompleteSpace H] in
/-- Rescaling by a positive real factor does not change the normalized state. -/
theorem unitVector_coe_smul_of_pos {r : ℝ} (hr : 0 < r) (x : H) :
    unitVector ((r : ℂ) • x) = unitVector x := by
  rw [Complex.coe_smul, unitVector, unitVector, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- For `τ ≥ 0`, the normalized state is the normalization of (ground component + excited part). -/
theorem normalizedState_eq (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) :
    normalizedState S c V τ = unitVector (groundComponent S c + excitedState S c τ) := by
  rw [normalizedState, S.imaginaryTimeState_eq V hc hτ,
    unitVector_coe_smul_of_pos (Real.exp_pos _)]

/-- Normalized projection limit, general form: with a gap `Δ > 0` above the ground level and a
nonzero ground component, the normalized state converges to the normalized ground component. -/
theorem normalizedState_tendsto_unitVector_groundComponent (S : SpectralSystem H) {c : ℕ → ℂ}
    (V : ℝ) (hc : Normalizable c) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ n, ¬ S.isGroundLevel n → Δ ≤ S.energy n - S.energy 0)
    (hU : groundComponent S c ≠ 0) :
    Tendsto (normalizedState S c V) atTop (𝓝 (unitVector (groundComponent S c))) := by
  have h := tendsto_unitVector hU (S.tendsto_groundComponent_add_excitedState hc hΔ hgap)
  refine h.congr' ?_
  refine (eventually_ge_atTop (0 : ℝ)).mono ?_
  intro τ hτ
  rw [S.normalizedState_eq V hc hτ]



/-- Summability of a constant multiple of a real sequence. -/
theorem summable_const_mul_iff {a : ℝ} (ha : a ≠ 0) {f : ℕ → ℝ} :
    Summable (fun n => a * f n) ↔ Summable f := by
  constructor
  · intro h
    refine (Summable.mul_left a⁻¹ h).congr fun n => ?_
    field_simp
  · exact fun h => Summable.mul_left a h

/-- Convergence of an eigenfunction expansion is equivalent to square-summability of its
coefficients. -/
theorem summable_smul_iff (S : SpectralSystem H) {a : ℕ → ℂ} :
    Summable (fun n => a n • S.eigenfunction n) ↔ Summable fun n => ‖a n‖ ^ 2 :=
  ⟨S.sq_summable_of_summable_smul, S.summable_smul⟩

/-- Convergence of the evolved state does not depend on the reference energy. -/
theorem summable_imaginaryTimeState_iff (S : SpectralSystem H) {c : ℕ → ℂ} (V V' : ℝ) (τ : ℝ) :
    Summable (fun n => imaginaryTimeAmplitude S c V τ n • S.eigenfunction n) ↔
      Summable (fun n => imaginaryTimeAmplitude S c V' τ n • S.eigenfunction n) := by
  rw [S.summable_smul_iff, S.summable_smul_iff]
  have hexp : ∀ n, Real.exp (-(S.energy n - V) * τ) ^ 2 =
      Real.exp (2 * ((V - V') * τ)) * Real.exp (-(S.energy n - V') * τ) ^ 2 := by
    intro n
    rw [exp_sq, exp_sq, ← Real.exp_add]
    congr 1
    ring
  have key : ∀ n, ‖imaginaryTimeAmplitude S c V τ n‖ ^ 2 =
      Real.exp (2 * ((V - V') * τ)) * (‖c n‖ ^ 2 * Real.exp (-(S.energy n - V') * τ) ^ 2) := by
    intro n
    rw [norm_sq_imaginaryTimeAmplitude, hexp n, mul_left_comm]
  have h1 : (fun n => Real.exp (2 * ((V - V') * τ)) *
      (‖c n‖ ^ 2 * Real.exp (-(S.energy n - V') * τ) ^ 2)) =
      (fun n => ‖imaginaryTimeAmplitude S c V τ n‖ ^ 2) := funext fun n => (key n).symm
  rw [← h1, summable_const_mul_iff (Real.exp_pos _).ne']
  simp only [norm_sq_imaginaryTimeAmplitude]

omit [CompleteSpace H] in
/-- Changing the reference energy rescales the evolved state by a positive factor. -/
theorem imaginaryTimeState_reference_energy (S : SpectralSystem H) {c : ℕ → ℂ} {V V' : ℝ} (τ : ℝ)
    (hs : Summable (fun n => imaginaryTimeAmplitude S c V' τ n • S.eigenfunction n)) :
    imaginaryTimeState S c V τ =
      (Real.exp ((V - V') * τ) : ℂ) • imaginaryTimeState S c V' τ := by
  have hk : (Real.exp ((V - V') * τ) : ℂ) = Complex.exp ((V - V') * τ : ℝ) := Complex.ofReal_exp _
  rw [imaginaryTimeState, imaginaryTimeState, ← hs.tsum_const_smul, hk]
  refine tsum_congr fun n => ?_
  rw [smul_smul]
  congr 1
  rw [imaginaryTimeAmplitude, imaginaryTimeAmplitude, mul_left_comm, ← Complex.exp_add]
  have hx : (V - V') * τ + -(S.energy n - V') * τ = -(S.energy n - V) * τ := by ring
  rw [← Complex.ofReal_add, hx]

/-- Changing the reference energy `V_ref` changes normalization only: the normalized state
`Ψ(τ) / ‖Ψ(τ)‖` does not depend on `V_ref`. -/
theorem normalizedState_reference_energy_independent (S : SpectralSystem H) {c : ℕ → ℂ}
    {V V' : ℝ} (τ : ℝ) : normalizedState S c V τ = normalizedState S c V' τ := by
  by_cases hs : Summable (fun n => imaginaryTimeAmplitude S c V' τ n • S.eigenfunction n)
  · rw [normalizedState, normalizedState, imaginaryTimeState_reference_energy S τ hs,
      unitVector_coe_smul_of_pos (Real.exp_pos _)]
  · have hs' : ¬ Summable (fun n => imaginaryTimeAmplitude S c V τ n • S.eigenfunction n) :=
      mt (S.summable_imaginaryTimeState_iff V V' τ).1 hs
    simp [normalizedState, imaginaryTimeState, tsum_eq_zero_of_not_summable hs,
      tsum_eq_zero_of_not_summable hs']

omit [CompleteSpace H] in
/-- Every level other than the ground level lies strictly above the ground level. -/
theorem energy_lt_of_not_isGroundLevel (S : SpectralSystem H) {n : ℕ}
    (h : ¬ S.isGroundLevel n) : S.energy 0 < S.energy n :=
  lt_of_le_of_ne (S.ground_le n) fun h' => h h'.symm

omit [CompleteSpace H] in
/-- With a nondecreasing ladder and at least one excited level, the excited levels are
uniformly separated from the ground level by a gap `Δ > 0`. -/
theorem exists_ground_gap (S : SpectralSystem H) (hladder : Monotone S.energy)
    (h : ∃ n, ¬ S.isGroundLevel n) :
    ∃ Δ > 0, ∀ n, ¬ S.isGroundLevel n → Δ ≤ S.energy n - S.energy 0 := by
  have hk := Nat.find_spec h
  have hkpos := S.energy_lt_of_not_isGroundLevel hk
  refine ⟨S.energy (Nat.find h) - S.energy 0, sub_pos.mpr hkpos, fun n hn => ?_⟩
  have hkn : Nat.find h ≤ n := by
    by_contra hcon
    exact hn (not_not.mp (Nat.find_min h (by omega)))
  have hle := hladder hkn
  linarith

omit [CompleteSpace H] in
/-- A nondecreasing ladder with a strict first gap `E_0 < E_1` has no ground level above index
`0`. -/
theorem not_isGroundLevel_of_ne_zero (S : SpectralSystem H) (hladder : Monotone S.energy)
    (h01 : S.energy 0 < S.energy 1) {n : ℕ} (hn : n ≠ 0) : ¬ S.isGroundLevel n := by
  intro h
  have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hle := hladder h1
  have hE : S.energy n = S.energy 0 := h
  linarith

omit [CompleteSpace H] in
/-- If `0` is the only ground level, the ground component is `c_0 • ψ_0`. -/
theorem groundComponent_eq_smul (S : SpectralSystem H) {c : ℕ → ℂ}
    (h : ∀ n, S.isGroundLevel n → n = 0) : groundComponent S c = c 0 • S.eigenfunction 0 := by
  have hs : HasSum (fun n => (if S.isGroundLevel n then c n else 0) • S.eigenfunction n)
      (c 0 • S.eigenfunction 0) := by
    have h0 : HasSum (fun n : ℕ => if n = 0 then c 0 • S.eigenfunction 0 else 0)
        (c 0 • S.eigenfunction 0) := hasSum_ite_eq 0 (c 0 • S.eigenfunction 0)
    refine HasSum.congr_fun h0 ?_
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [ChemLean.Kernel.SpectralModel.zero_isGroundLevel]
    · have hg : ¬ S.isGroundLevel n := fun hg => hn (h n hg)
      simp [hg, hn]
  rw [groundComponent, hs.tsum_eq]

omit [CompleteSpace H] in
/-- The normalized state `(z • ψ_n) / ‖z • ψ_n‖` is `(z / ‖z‖) • ψ_n`. -/
theorem unitVector_smul_eigenfunction (S : SpectralSystem H) {z : ℂ} (n : ℕ) :
    unitVector (z • S.eigenfunction n) = ((‖z‖ : ℂ)⁻¹ * z) • S.eigenfunction n := by
  have h1 : unitVector (z • S.eigenfunction n) = (‖z‖⁻¹ : ℝ) • (z • S.eigenfunction n) := by
    rw [unitVector, norm_smul, S.eigenfunction_norm n, mul_one]
  rw [h1, ← smul_assoc]
  simp only [Complex.real_smul, Complex.ofReal_inv]

/-- Ratio of the amplitude of level `n` to the ground amplitude, for `τ ≥ 0` and `c_0 ≠ 0`. -/
theorem amplitudeRatio_eq (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) (hc0 : c 0 ≠ 0) (n : ℕ) :
    amplitudeRatio S c V τ n = (c n / c 0) * Complex.exp (-(S.energy n - S.energy 0) * τ : ℝ) := by
  have h0 : imaginaryTimeAmplitude S c V τ 0 ≠ 0 := S.imaginaryTimeAmplitude_ne_zero hc0
  rw [amplitudeRatio, S.amplitude_eq V hc hτ n, S.amplitude_eq V hc hτ 0, imaginaryTimeAmplitude,
    imaginaryTimeAmplitude]
  have hr : -(S.energy n - S.energy 0) * τ = -(S.energy n - V) * τ - -(S.energy 0 - V) * τ := by
    ring
  rw [hr, Complex.ofReal_sub, Complex.exp_sub]
  field_simp

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- `e^{-δ τ} → 0` as `τ → ∞` for `δ > 0`. -/
theorem tendsto_exp_neg_const_mul_atTop_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ => Real.exp (-δ * τ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))

/-- Each excited amplitude relative to the ground amplitude decays to zero. -/
theorem amplitudeRatio_tendsto_zero (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ)
    (hc : Normalizable c) (hc0 : c 0 ≠ 0) {n : ℕ} (hn : S.energy 0 < S.energy n) :
    Tendsto (fun τ => amplitudeRatio S c V τ n) atTop (𝓝 0) := by
  have hexp : Tendsto (fun τ : ℝ => Complex.exp (-(S.energy n - S.energy 0) * τ : ℝ)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => ((Real.exp (-(S.energy n - S.energy 0) * τ) : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_exp_neg_const_mul_atTop_zero (sub_pos.mpr hn))
    refine h1.congr' ?_
    exact Eventually.of_forall fun τ => Complex.ofReal_exp _
  have hm : Tendsto (fun τ : ℝ =>
      (c n / c 0) * Complex.exp (-(S.energy n - S.energy 0) * τ : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c n / c 0)).mul hexp
  exact hm.congr' ((eventually_ge_atTop (0 : ℝ)).mono
    fun τ hτ => (S.amplitudeRatio_eq V hc hτ hc0 n).symm)



/-- A convergent eigenfunction expansion has nonzero norm when one coefficient is nonzero. -/
theorem norm_pos_of_sq_summable (S : SpectralSystem H) {a : ℕ → ℂ}
    (h : Summable fun n => a n • S.eigenfunction n) {m : ℕ} (hm : a m ≠ 0) :
    0 < ‖∑' n, a n • S.eigenfunction n‖ := by
  have hs := S.sq_summable_of_summable_smul h
  have hterm : 0 < ‖a m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hle : ‖a m‖ ^ 2 ≤ ∑' n, ‖a n‖ ^ 2 := Summable.le_tsum hs m (fun n _ => sq_nonneg _)
  have hsq := S.norm_sq_smul h
  rw [norm_pos_iff, ← norm_ne_zero_iff]
  intro h0
  rw [h0] at hsq
  simp at hsq
  rw [← hsq] at hle
  linarith

omit [CompleteSpace H] in
/-- Amplitude of an eigenfunction in the normalized state. -/
theorem inner_normalizedState (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) (n : ℕ) :
    ⟪S.eigenfunction n, normalizedState S c V τ⟫ =
      ((‖imaginaryTimeState S c V τ‖⁻¹ : ℝ) : ℂ) * amplitude S c V τ n := by
  rw [normalizedState, unitVector, amplitude, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right]
  rfl

/-- The evolved state never vanishes when the ground amplitude is nonzero (`τ ≥ 0`). -/
theorem norm_imaginaryTimeState_pos (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) {τ : ℝ}
    (hc : Normalizable c) (hτ : 0 ≤ τ) (hc0 : c 0 ≠ 0) :
    0 < ‖imaginaryTimeState S c V τ‖ :=
  S.norm_pos_of_sq_summable (S.summable_imaginaryTimeState V hc hτ)
    (S.imaginaryTimeAmplitude_ne_zero hc0)

omit [CompleteSpace H] in
/-- If the amplitude of the eigenfunction `ψ_m` in a state is nonzero, the state differs from
every eigenfunction `ψ_n` orthogonal to `ψ_m`. -/
theorem ne_of_amplitude_ne (S : SpectralSystem H) {x : H} {m n : ℕ} (hmn : m ≠ n)
    (hx : ⟪S.eigenfunction m, x⟫ ≠ 0) : x ≠ S.eigenfunction n := by
  intro h
  rw [h, S.eigenfunction_orthogonal m n hmn] at hx
  exact hx rfl

omit [CompleteSpace H] in
/-- The normalized state written as the card's spectral expansion:
`Ψ(τ) / ‖Ψ(τ)‖` with `Ψ(τ) = ∑_n c_n e^{-(E_n - V) τ} ψ_n`. -/
theorem normalizedState_eq_expansion (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) (τ : ℝ) :
    normalizedState S c V τ =
      unitVector (∑' n, (c n * Complex.exp (-(S.energy n - V) * τ : ℝ)) • S.eigenfunction n) :=
  rfl

omit [CompleteSpace H] in
/-- Packing: a raw energy ladder `E` with `E_0 ≤ E_n` and a raw orthonormal family `ψ` form a
`SpectralSystem`. -/
def mkOfOrthonormal (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n) (ψ : ℕ → H) (hψ : Orthonormal ℂ ψ) :
    SpectralSystem H where
  energy := E
  ground_le := hE
  eigenfunction := ψ
  eigenfunction_norm := hψ.1
  eigenfunction_orthogonal := hψ.2

omit [CompleteSpace H] in
/-- Energy ladder of the packed system. -/
theorem mkOfOrthonormal_energy (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n) (ψ : ℕ → H)
    (hψ : Orthonormal ℂ ψ) : (mkOfOrthonormal E hE ψ hψ).energy = E := rfl

omit [CompleteSpace H] in
/-- Eigenfunctions of the packed system. -/
theorem mkOfOrthonormal_eigenfunction (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n) (ψ : ℕ → H)
    (hψ : Orthonormal ℂ ψ) : (mkOfOrthonormal E hE ψ hψ).eigenfunction = ψ := rfl

end SpectralSystem

end

end ChemLean.ITSP
