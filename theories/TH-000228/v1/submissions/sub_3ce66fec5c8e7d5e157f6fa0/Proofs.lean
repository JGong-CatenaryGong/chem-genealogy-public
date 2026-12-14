import Statements

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# CRABI — proofs
-/

namespace CRABI

/-! ## Sums of the bright state -/

theorem sqrt_sq_cast {N : ℕ} (hN : 0 < N) :
    Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
  Real.mul_self_sqrt (Nat.cast_nonneg N)

theorem sqrt_ne_zero {N : ℕ} (hN : 0 < N) : Real.sqrt (N : ℝ) ≠ 0 := by
  refine ne_of_gt (Real.sqrt_pos.mpr ?_)
  exact_mod_cast hN

theorem sum_bright {N : ℕ} (hN : 0 < N) :
    Finset.univ.sum (fun _ : Fin N => (1 : ℝ) / Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsne := sqrt_ne_zero hN
  rw [mul_one_div, div_eq_iff hsne]
  exact (sqrt_sq_cast hN).symm

/-! ## Inner products -/

theorem bright_norm {N : ℕ} (hN : 0 < N) : dot (bright N) (bright N) = 1 := by
  unfold dot bright
  simp only [mul_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsne := sqrt_ne_zero hN
  field_simp
  rw [sq]
  exact (sqrt_sq_cast hN).symm

theorem bright_orthogonal (N : ℕ) : dot (photon N) (bright N) = 0 := by
  unfold dot photon bright
  simp

/-! ## Coupling -/

theorem bright_coupling (N : ℕ) (ω g : ℝ) (hN : 0 < N) :
    (ham N ω g (bright N)).1 = coupling g N := by
  unfold ham bright coupling
  simp only [mul_zero, zero_add]
  rw [sum_bright hN]

/-! ## Dressed states -/

theorem dressed_eigen (N : ℕ) (ω g σ : ℝ) (hN : 0 < N) (hσ : σ ^ 2 = 1) :
    ham N ω g (dressed N σ) = smulS (dressedEnergy ω g N σ) (dressed N σ) := by
  have hs := sqrt_sq_cast hN
  have hsne := sqrt_ne_zero hN
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold ham dressed smulS addS photon bright dressedEnergy
  have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := by
    rw [sq]
    exact sqrt_sq_cast hN
  apply Prod.ext
  · simp only [mul_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring_nf
    rw [hsq]
    ring
  · funext j
    simp only [mul_zero, zero_add, mul_one]
    field_simp
    ring_nf
    rw [hσ]
    ring

theorem splitting_eq (ω g : ℝ) (N : ℕ) (hN : 0 < N) (hg : 0 < g) :
    dressedEnergy ω g N 1 - ω - (dressedEnergy ω g N (-1) - ω) = splitting g N := by
  unfold dressedEnergy splitting
  ring

theorem jc_reduction (g : ℝ) : splitting g 1 = 2 * g := by
  unfold splitting
  simp

/-! ## Dark states -/

theorem dark_eigen (N : ℕ) (ω g : ℝ) (c : Fin N → ℝ) (h : isDark c) :
    ham N ω g (dark c) = smulS ω (dark c) ∧ (ham N ω g (dark c)).1 = 0 := by
  have h1 : (ham N ω g (dark c)).1 = 0 := by
    have h' : Finset.univ.sum (fun j : Fin N => c j) = 0 := h
    unfold ham dark
    simp [h']
  refine ⟨?_, h1⟩
  apply Prod.ext
  · rw [h1]
    simp [smulS, dark]
  · funext j
    unfold ham dark smulS
    simp

theorem dark_orthogonal (N : ℕ) (c : Fin N → ℝ) (h : isDark c) :
    dot (dark c) (bright N) = 0 := by
  unfold dot dark bright isDark at *
  simp only [mul_zero, zero_add]
  rw [← Finset.sum_mul, h]
  ring

/-! ## Dimension of the dark subspace -/

theorem range_sumLM (N : ℕ) (hN : 0 < N) : LinearMap.range (sumLM N) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  let i0 : Fin N := ⟨0, hN⟩
  refine ⟨fun j => if j = i0 then y else 0, ?_⟩
  unfold sumLM
  simp [i0]

theorem dark_finrank (N : ℕ) (hN : 0 < N) :
    Module.finrank ℝ (LinearMap.ker (sumLM N)) = N - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumLM N)
  have hV : Module.finrank ℝ (Fin N → ℝ) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrange := range_sumLM N hN
  rw [hrange, finrank_top, Module.finrank_self, hV] at h
  omega

/-! ## Monotonicity and kernel spectral model -/

theorem splitting_mono (g : ℝ) (N : ℕ) (hg : 0 < g) :
    splitting g N < splitting g (N + 1) := by
  unfold splitting
  have hsqrt : Real.sqrt (N : ℝ) < Real.sqrt ((N : ℝ) + 1) := by
    have hlt : (N : ℝ) < (N : ℝ) + 1 := by linarith
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg N) hlt
  have h2 : (0 : ℝ) < 2 * g := by linarith
  have h := mul_lt_mul_of_pos_left hsqrt h2
  push_cast
  simpa [mul_assoc] using h

theorem spectral_model (ω g : ℝ) (N : ℕ) (hg : 0 < g) :
    ∃ M : ChemLean.Kernel.SpectralModel,
      M.energy 0 = ω - g * Real.sqrt (N : ℝ) ∧
      M.energy 1 = ω + g * Real.sqrt (N : ℝ) := by
  refine ⟨{
    energy := fun n => if n = 0 then ω - g * Real.sqrt (N : ℝ)
      else ω + g * Real.sqrt (N : ℝ)
    ground_le := by
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn]
        have hsqrt : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        nlinarith
  }, ?_, ?_⟩
  · simp
  · simp

/-! ## Composite result -/

theorem Result_proof (ω g : ℝ) (N : ℕ) (hN : 0 < N) (hg : 0 < g) : Result ω g N := by
  intro _ _
  exact ⟨fun _ => bright_norm hN, bright_orthogonal N,
    fun ω' => bright_coupling N ω' g hN,
    fun σ hσ => dressed_eigen N ω g σ hN hσ,
    fun _ _ => splitting_eq ω g N hN hg,
    jc_reduction g,
    fun c hc => dark_eigen N ω g c hc,
    dark_orthogonal N,
    fun _ => dark_finrank N hN⟩

/-! ## Concrete witness: `N = 4` gives a doubled coupling -/

theorem witness :
    splitting 1 4 = 4 ∧
    splitting 1 1 = 2 ∧
    (ham 4 1 1 (bright 4)).1 = 2 ∧
    (ham 2 (1 : ℝ) 1 (dark (fun j : Fin 2 => if j = 0 then 1 else -1))).1 = 0 ∧
    Module.finrank ℝ (LinearMap.ker (sumLM 2)) = 1 := by
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
  have hcast4 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  have hcast1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold splitting
    rw [hcast4, h4]
    norm_num
  · unfold splitting
    rw [hcast1, h1]
    norm_num
  · unfold ham bright
    simp only [mul_zero, zero_add, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast4, h4]
    norm_num
  · refine (dark_eigen 2 1 1 (fun j : Fin 2 => if j = 0 then (1 : ℝ) else -1) ?_).2
    unfold isDark
    rw [Fin.sum_univ_two]
    norm_num
  · exact dark_finrank 2 (by norm_num)

end CRABI
