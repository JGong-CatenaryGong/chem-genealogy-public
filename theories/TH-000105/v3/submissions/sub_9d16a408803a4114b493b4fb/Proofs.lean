/-
Fano lineshape (TH-000105): assembled results.

`fano_ideal_profile` bundles every clause of the theory card for the ideal
isolated single-resonance profile, and `fano_ideal_profile_energy` restates the
zero and the maximum on the physical energy axis. The `nontrivial_*` lemmas are
concrete numerical checks showing that the statements are not vacuous and that
the bound is attained strictly only at `ε = 1/q`.
-/
import Statements

namespace FANO

open Filter Topology

/-- Bundled statement of the ideal isolated Fano profile with positive scale `D`:
the profile vanishes at `ε = -q`, tends to `D^2` at `ε → ±∞`, is nonnegative,
is bounded by `D^2 (1 + q^2)`, attains that bound at `ε = 1/q` when `q ≠ 0` and
only there, and degenerates to the symmetric antiresonance for `q = 0`. -/
theorem fano_ideal_profile (D q : ℝ) (hD : 0 < D) :
    profile D q (-q) = 0 ∧
      Tendsto (fun ε : ℝ => profile D q ε) atTop (𝓝 (D ^ 2)) ∧
      Tendsto (fun ε : ℝ => profile D q ε) atBot (𝓝 (D ^ 2)) ∧
      (∀ ε : ℝ, 0 ≤ profile D q ε) ∧
      (∀ ε : ℝ, profile D q ε ≤ D ^ 2 * (1 + q ^ 2)) ∧
      (q ≠ 0 → profile D q (1 / q) = D ^ 2 * (1 + q ^ 2)) ∧
      (q ≠ 0 → ∀ ε : ℝ, profile D q ε = D ^ 2 * (1 + q ^ 2) → ε = 1 / q) ∧
      (q = 0 → ∀ ε : ℝ, profile D 0 ε = D ^ 2 * ε ^ 2 / (1 + ε ^ 2)) ∧
      (q = 0 → ∀ ε : ℝ, profile D 0 (-ε) = profile D 0 ε) := by
  refine ⟨profile_zero D q, profile_tendsto_atTop D q, profile_tendsto_atBot D q,
    fun ε => profile_nonneg D q ε, fun ε => profile_le_max D q ε (le_of_lt hD),
    ?_, ?_, ?_, ?_⟩
  · intro hq
    exact profile_at_inv D q hq
  · intro hq ε h
    exact (profile_eq_max_iff D q ε hD hq).mp h
  · intro _ ε
    exact profile_q_zero D ε
  · intro _ ε
    exact profile_q_zero_even D ε

/-- Energy-axis version of the Fano statement for `Γ > 0`: the lineshape vanishes
at `E = E_r - q Γ / 2`, never exceeds `D^2 (1 + q^2)`, and for `q ≠ 0` attains
that value at `E = E_r + Γ / (2 q)`. -/
theorem fano_ideal_profile_energy (D q Γ E_r : ℝ) (hD : 0 < D) (hΓ : 0 < Γ) :
    lineShape D q Γ E_r (E_r - q * Γ / 2) = 0 ∧
      (∀ E : ℝ, lineShape D q Γ E_r E ≤ D ^ 2 * (1 + q ^ 2)) ∧
      (q ≠ 0 → lineShape D q Γ E_r (E_r + Γ / (2 * q)) = D ^ 2 * (1 + q ^ 2)) := by
  have hΓne : Γ ≠ 0 := ne_of_gt hΓ
  refine ⟨?_, ?_, ?_⟩
  · have hred : reducedEnergy Γ E_r (E_r - q * Γ / 2) = -q := by
      unfold reducedEnergy
      field_simp
      ring
    unfold lineShape
    rw [hred]
    exact profile_zero D q
  · intro E
    exact profile_le_max D q (reducedEnergy Γ E_r E) (le_of_lt hD)
  · intro hq
    exact (lineShape_max_at D q Γ E_r (le_of_lt hD) hq hΓne).1

/-- Concrete check: with `D = 2`, `q = 3` the profile vanishes at `ε = -3`. -/
theorem nontrivial_zero_value : profile 2 3 (-3) = 0 := by
  unfold profile
  norm_num

/-- Concrete check: with `D = 1`, `q = 2` the maximum value `5` is attained at `ε = 1/2`. -/
theorem nontrivial_max_value : profile 1 2 (1 / 2) = 5 := by
  unfold profile
  norm_num

/-- Concrete check: the bound is strict away from `ε = 1/q`; at `ε = 0` the value is `4 < 5`. -/
theorem nontrivial_strict_below : profile 1 2 0 = 4 ∧ profile 1 2 0 < 1 ^ 2 * (1 + 2 ^ 2) := by
  constructor <;> norm_num [profile]

/-- Concrete check: the profile is not identically zero. -/
theorem nontrivial_not_identically_zero : ∃ ε : ℝ, profile 1 2 ε ≠ 0 :=
  ⟨0, by norm_num [profile]⟩

/-- Concrete check: the asymptotic value `D^2 = 1` differs from the value at `ε = 0`,
so the limit clause is a genuine asymptotic statement. -/
theorem nontrivial_limit_value : profile 1 2 0 = 4 ∧ profile 1 2 0 ≠ (1 : ℝ) ^ 2 := by
  constructor <;> norm_num [profile]

/-- Concrete check: at `q = 0` the profile takes the antiresonance value `4/5`. -/
theorem nontrivial_antiresonance : profile 1 0 2 = 4 / 5 := by
  norm_num [profile]

/-- Concrete check: on the energy axis with `D = 2`, `q = 3`, `Γ = 4`, `E_r = 1` the
lineshape vanishes at `E = E_r - q Γ / 2 = -5`. -/
theorem nontrivial_lineShape_zero : lineShape 2 3 4 1 (1 - 3 * 4 / 2) = 0 := by
  unfold lineShape reducedEnergy profile
  norm_num

end FANO
