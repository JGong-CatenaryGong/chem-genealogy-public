/-
  Rouse Normal Modes — relaxation spectrum and chain-length scaling.
  Rouse 简正模 — 松弛谱与链长标度。

  Proves that the relaxation rate is the spectral stiffness `k λ_p / ζ`, that
  `τ_1` is the slowest internal time, and the quadratic asymptotic law
  `τ_1 / N² → ζ b² / (3 π² k_B T)`.
  证明松弛速率等于谱刚度 `k λ_p / ζ`、`τ_1` 是最慢内模时间，以及二次渐近律
  `τ_1 / N² → ζ b² / (3 π² k_B T)`。
-/
import Proofs.Orthogonality

set_option maxHeartbeats 800000

open Finset Filter
open scoped BigOperators Topology

namespace Rouse

noncomputable section

/-! ### Spectral origin of the relaxation rate / 松弛速率的谱来源 -/

lemma rouseRate_eq_spectral (kB T ζ b : ℝ) (N p : ℕ) (hb : b ≠ 0) (hζ : ζ ≠ 0) :
    rouseRate kB T ζ b N p = springConstant kB T b * rouseEigenvalue N p / ζ := by
  unfold rouseRate springConstant rouseEigenvalue
  field_simp
  ring

lemma rouseTau_eq_spectral (kB T ζ b : ℝ) (N p : ℕ) (hb : b ≠ 0) (hζ : ζ ≠ 0)
    (h : springConstant kB T b * rouseEigenvalue N p ≠ 0) :
    rouseTau kB T ζ b N p = ζ / (springConstant kB T b * rouseEigenvalue N p) := by
  unfold rouseTau
  rw [rouseRate_eq_spectral kB T ζ b N p hb hζ]
  field_simp

lemma rouseTau_eq_formula (kB T ζ b : ℝ) (N p : ℕ)
    (hb : b ≠ 0) (hζ : ζ ≠ 0) (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hsin : Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ≠ 0) :
    rouseTau kB T ζ b N p =
      ζ * b ^ 2 / (12 * kB * T * Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2) := by
  unfold rouseTau rouseRate
  field_simp

/-! ### The slowest internal mode / 最慢内模 -/

lemma sin_sq_theta_le (N p : ℕ) (hN : 0 < N) (hp0 : 1 ≤ p) (hpN : p < N) :
    Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 ≤
      Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hθ0 : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hθ1 : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hpθ0 : 0 ≤ (p : ℝ) * Real.pi / (2 * (N : ℝ)) := by positivity
  have hpθ1 : (p : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hden]
    have hpN' : (p : ℝ) < (N : ℝ) := by exact_mod_cast hpN
    nlinarith [Real.pi_pos]
  have hθle : Real.pi / (2 * (N : ℝ)) ≤ (p : ℝ) * Real.pi / (2 * (N : ℝ)) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
    calc Real.pi / (2 * (N : ℝ)) = Real.pi / (2 * (N : ℝ)) * 1 := by ring
      _ ≤ Real.pi / (2 * (N : ℝ)) * (p : ℝ) :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = (p : ℝ) * Real.pi / (2 * (N : ℝ)) := by ring
  have hsin : Real.sin (Real.pi / (2 * (N : ℝ))) ≤
      Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hθ1⟩
      ⟨by linarith [Real.pi_pos], hpθ1⟩
      hθle
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (2 * (N : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsinp_nonneg : 0 ≤ Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpθ0 (by linarith [Real.pi_pos])
  nlinarith [hsin, hsin_nonneg, hsinp_nonneg]

theorem tau_one_slowest (kB T ζ b : ℝ) (N p : ℕ)
    (hkB : 0 < kB) (hT : 0 < T) (hζ : 0 < ζ) (hb : 0 < b)
    (hN : 0 < N) (hp0 : 1 ≤ p) (hpN : p < N) :
    rouseTau kB T ζ b N p ≤ rouseTau kB T ζ b N 1 := by
  have hC : 0 < 12 * kB * T / (ζ * b ^ 2) := by positivity
  have hsq := sin_sq_theta_le N p hN hp0 hpN
  have hrate : rouseRate kB T ζ b N 1 ≤ rouseRate kB T ζ b N p := by
    unfold rouseRate
    norm_num
    exact mul_le_mul_of_nonneg_left hsq (le_of_lt hC)
  have hsin1 : 0 < Real.sin (Real.pi / (2 * (N : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hden : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hpos1 : 0 < rouseRate kB T ζ b N 1 := by
    unfold rouseRate
    norm_num
    have : 0 < Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := pow_pos hsin1 2
    positivity
  unfold rouseTau
  simpa [one_div] using one_div_le_one_div_of_le hpos1 hrate

/-! ### Quadratic chain-length scaling / 二次链长标度 -/

theorem tauOne_asymptotic (kB T ζ b : ℝ) (hkB : 0 < kB) (hT : 0 < T) (hζ : 0 < ζ)
    (hb : 0 < b) :
    Tendsto (fun N : ℕ => tauOne kB T ζ b N / (N : ℝ) ^ 2) atTop
      (nhds (ζ * b ^ 2 / (3 * Real.pi ^ 2 * kB * T))) := by
  set C : ℝ := ζ * b ^ 2 / (3 * Real.pi ^ 2 * kB * T) with hC
  have hbase : Tendsto (fun N : ℕ =>
      Real.sin (Real.pi / (2 * (N : ℝ))) / (Real.pi / (2 * (N : ℝ)))) atTop (nhds 1) := by
    have hu0 : Tendsto (fun N : ℕ => Real.pi / (2 * (N : ℝ))) atTop (nhds 0) := by
      have h := tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2)
      convert h using 2 with N
      field_simp
    have hu : Tendsto (fun N : ℕ => Real.pi / (2 * (N : ℝ))) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · exact hu0
      · filter_upwards [eventually_ge_atTop 1] with N hN
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        positivity
    exact Real.tendsto_sin_div_nhdsNE_zero.comp hu
  have hsq : Tendsto (fun N : ℕ =>
      (Real.sin (Real.pi / (2 * (N : ℝ))) / (Real.pi / (2 * (N : ℝ)))) ^ 2) atTop (nhds 1) := by
    simpa using hbase.pow 2
  have hinv : Tendsto (fun N : ℕ =>
      ((Real.sin (Real.pi / (2 * (N : ℝ))) / (Real.pi / (2 * (N : ℝ)))) ^ 2)⁻¹)
      atTop (nhds 1) := by
    simpa using hsq.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hmain : Tendsto (fun N : ℕ => C *
      ((Real.sin (Real.pi / (2 * (N : ℝ))) / (Real.pi / (2 * (N : ℝ)))) ^ 2)⁻¹)
      atTop (nhds C) := by
    simpa using hinv.const_mul C
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsin : Real.sin (Real.pi / (2 * (N : ℝ))) ≠ 0 := by
    apply sin_ne_zero_of_bounds
    · positivity
    · have : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
      nlinarith [Real.pi_pos]
    · have hden : 0 < 2 * (N : ℝ) := by positivity
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [div_lt_iff₀ hden]
      nlinarith [Real.pi_pos]
  rw [hC]
  unfold tauOne rouseTau rouseRate
  field_simp [hNpos.ne', hsin, Real.pi_ne_zero, ne_of_gt hkB, ne_of_gt hT,
    ne_of_gt hζ, ne_of_gt hb]
  ring

end
end Rouse
