/-
  ChemLean — Weyl's inequality for Hermitian Hamiltonians (TH-000172), statements.

  The card-facing results (all for Hermitian `N × N` matrices over `ℂ`, with the
  eigenvalues `E_1 ≤ E_2 ≤ ⋯ ≤ E_N` listed increasingly and repeated by algebraic
  multiplicity):

  * `weyl_upper` — card inequality (i):
    if `p + q ≤ N + 1`, then `E_p(H₀) + E_q(H') ≤ E_{p+q-1}(H₀+H')`;
  * `weyl_lower` — card inequality (ii):
    if `p + q ≥ N + 1`, then `E_{p+q-N}(H₀+H') ≤ E_p(H₀) + E_q(H')`;
  * `weyl_ground`, `weyl_top` — the card's endpoint bounds
    `E_1(H₀+H') ≥ E_1(H₀)+E_1(H')` and `E_N(H₀+H') ≤ E_N(H₀)+E_N(H')`;
  * `weyl_psd`, `weyl_nsd` — monotonicity under a semidefinite perturbation
    (`H' ⪰ 0` increases every `E_k`, `H' ⪯ 0` decreases every `E_k`);
  * `weyl_norm` — Lipschitz spectral stability
    `|E_k(H₀+H') - E_k(H₀)| ≤ max(|E_1(H')|, |E_N(H')|)`.

  Non-triviality checks: `OneDim.psd_witness_ineq` instantiates `weyl_psd` on a
  concrete one-dimensional model (with `E_1` computed by `lam_one`), and
  `OneDim.nsd_counterexample` shows that the monotonicity conclusion fails for a
  negative perturbation, so the semidefiniteness hypothesis is not vacuous.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

open Matrix
open scoped ComplexConjugate
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

namespace ChemLean.WeylHerm

variable {N : ℕ}

/-- **Weyl inequality (i)**: if `p + q ≤ N + 1`, then
`E_p(H₀) + E_q(H') ≤ E_{p+q-1}(H₀+H')`. -/
theorem weyl_upper {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hpq : p + q ≤ N + 1) :
    energy hA p + energy hB q ≤ energy (hA.add hB) (p + q - 1) := by
  rw [energy_eq hp1 hpN, energy_eq hq1 hqN,
    energy_eq (show 1 ≤ p + q - 1 by omega) (show p + q - 1 ≤ N by omega)]
  have hi : N - p < N := by omega
  have hj : N - q < N := by omega
  have hij : N - 1 ≤ (N - p) + (N - q) := by omega
  have hcore := lam_le_add hA hB (N - p) (N - q) hi hj hij
  have heq : lam (hA.add hB) ((N - p) + (N - q) + 1 - N) (by omega) =
      lam (hA.add hB) (N - (p + q - 1)) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  exact heq ▸ hcore

/-- **Weyl inequality (ii)**: if `p + q ≥ N + 1`, then
`E_{p+q-N}(H₀+H') ≤ E_p(H₀) + E_q(H')`. -/
theorem weyl_lower {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hpq : N + 1 ≤ p + q) :
    energy (hA.add hB) (p + q - N) ≤ energy hA p + energy hB q := by
  rw [energy_eq hp1 hpN, energy_eq hq1 hqN,
    energy_eq (show 1 ≤ p + q - N by omega) (show p + q - N ≤ N by omega)]
  have hi : N - p < N := by omega
  have hj : N - q < N := by omega
  have hij : (N - p) + (N - q) ≤ N - 1 := by omega
  have hcore := lam_add_le hA hB (N - p) (N - q) hi hj hij
  have heq : lam (hA.add hB) ((N - p) + (N - q)) (by omega) =
      lam (hA.add hB) (N - (p + q - N)) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  exact heq ▸ hcore

/-- **Ground-state bound**: `E_1(H₀+H') ≥ E_1(H₀) + E_1(H')`. -/
theorem weyl_ground {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) :
    energy (hA.add hB) 1 ≥ energy hA 1 + energy hB 1 := by
  have h := weyl_upper hA hB (N := N) (p := 1) (q := 1) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simpa using h

/-- **Top-state bound**: `E_N(H₀+H') ≤ E_N(H₀) + E_N(H')`. -/
theorem weyl_top {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) :
    energy (hA.add hB) N ≤ energy hA N + energy hB N := by
  have h := weyl_lower hA hB (N := N) (p := N) (q := N) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simpa using h

/-- **Positive perturbation**: if `H' ⪰ 0`, then `E_k(H₀+H') ≥ E_k(H₀)`. -/
theorem weyl_psd {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBpsd : IsPosSemidef B) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    energy hA k ≤ energy (hA.add hB) k := by
  have hN : 1 ≤ N := by omega
  rw [energy_eq hk1 hkN, energy_eq hk1 hkN]
  have hi : N - k < N := by omega
  have hj : N - 1 < N := by omega
  have hcore := lam_le_add hA hB (N - k) (N - 1) hi hj (by omega)
  have heq : lam (hA.add hB) ((N - k) + (N - 1) + 1 - N) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq] at hcore
  have hnn := lam_last_nonneg hB hBpsd hN
  linarith

/-- **Negative perturbation**: if `H' ⪯ 0`, then `E_k(H₀+H') ≤ E_k(H₀)`. -/
theorem weyl_nsd {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBnsd : IsNegSemidef B) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    energy (hA.add hB) k ≤ energy hA k := by
  have hN : 1 ≤ N := by omega
  rw [energy_eq hk1 hkN, energy_eq hk1 hkN]
  have hi : N - k < N := by omega
  have hj : (0 : ℕ) < N := by omega
  have hcore := lam_add_le hA hB (N - k) 0 hi hj (by omega)
  have heq : lam (hA.add hB) ((N - k) + 0) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq] at hcore
  have hnp := lam_first_nonpos hB hBnsd hN
  linarith

/-- If `a ≤ d ≤ b`, then `|d| ≤ max |a| |b|`. -/
lemma abs_le_max_abs_of_le {a b d : ℝ} (h1 : a ≤ d) (h2 : d ≤ b) :
    |d| ≤ max |a| |b| := by
  apply abs_le.mpr
  constructor
  · calc -max |a| |b| ≤ -|a| := by linarith [le_max_left |a| |b|]
      _ ≤ a := neg_abs_le a
      _ ≤ d := h1
  · calc d ≤ b := h2
      _ ≤ |b| := le_abs_self b
      _ ≤ max |a| |b| := le_max_right _ _

/-- **Lipschitz spectral stability**: `|E_k(H₀+H') − E_k(H₀)| ≤ ‖H'‖_op` with
`‖H'‖_op = max(|E_1(H')|, |E_N(H')|)`. -/
theorem weyl_norm {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    |energy (hA.add hB) k - energy hA k| ≤ opNorm hB := by
  rw [energy_eq hk1 hkN, energy_eq hk1 hkN]
  have hi : N - k < N := by omega
  have hupp := lam_add_le hA hB (N - k) 0 hi (by omega) (by omega)
  have heq1 : lam (hA.add hB) ((N - k) + 0) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq1] at hupp
  have hlow := lam_le_add hA hB (N - k) (N - 1) hi (by omega) (by omega)
  have heq2 : lam (hA.add hB) ((N - k) + (N - 1) + 1 - N) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq2] at hlow
  have hopen : opNorm hB = max |lam hB (N - 1) (by omega)| |lam hB 0 (by omega)| := by
    unfold opNorm
    rw [energy_eq (show 1 ≤ 1 by omega) (by omega),
      energy_eq (show 1 ≤ N by omega) (by omega)]
    simp only [Nat.sub_self]
  rw [hopen]
  apply abs_le_max_abs_of_le <;> linarith

namespace OneDim

/-- Concrete instance of `weyl_psd` in one dimension:
`E_1(mat 0) ≤ E_1(mat 0 + mat 1)`. -/
theorem psd_witness_ineq :
    energy (mat_hermitian (0 : ℝ)) 1 ≤
      energy ((mat_hermitian (0 : ℝ)).add (mat_hermitian (1 : ℝ))) 1 :=
  weyl_psd (mat_hermitian (0 : ℝ)) (mat_hermitian (1 : ℝ))
    (isPosSemidef_mat (by norm_num)) (by norm_num) (by norm_num)

/-- The two ends of `psd_witness_ineq` evaluate to `0` and `1`. -/
theorem psd_witness_values :
    energy ((mat_hermitian (0 : ℝ)).add (mat_hermitian (1 : ℝ))) 1 = 1 ∧
      energy (mat_hermitian (0 : ℝ)) 1 = 0 := by
  constructor
  · rw [energy_congr ((mat_hermitian (0 : ℝ)).add (mat_hermitian (1 : ℝ)))
      (mat_hermitian (1 : ℝ)) (by ext i j; fin_cases i; fin_cases j; simp [mat]) 1]
    exact energy_mat 1
  · exact energy_mat 0

/-- The PSD hypothesis is not redundant: `mat (-1)` is not positive semidefinite and
the monotonicity conclusion fails for it. -/
theorem nsd_counterexample :
    ¬ IsPosSemidef (mat (-1 : ℝ)) ∧
      energy ((mat_hermitian (0 : ℝ)).add (mat_hermitian (-1 : ℝ))) 1 <
        energy (mat_hermitian (0 : ℝ)) 1 := by
  constructor
  · exact not_isPosSemidef_mat (by norm_num)
  · rw [energy_congr ((mat_hermitian (0 : ℝ)).add (mat_hermitian (-1 : ℝ)))
      (mat_hermitian (-1 : ℝ)) (by ext i j; fin_cases i; fin_cases j; simp [mat]) 1,
      energy_mat (-1), energy_mat 0]
    norm_num

end OneDim


end ChemLean.WeylHerm
