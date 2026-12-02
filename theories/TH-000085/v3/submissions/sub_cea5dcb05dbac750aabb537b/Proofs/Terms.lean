/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Term algebra module: per-term inequalities and exact attainment for the
  four force-field term classes, the congruence of the steric energy in
  the nuclear coordinates, and the lower bounds used by the global
  minimization theorem.

  Key content:
  * `bondTerm_nonneg`, `angleTerm_nonneg`, `torsionTerm_nonneg` — the
    harmonic and cosine terms are nonnegative for every configuration;
  * `ljPairEnergy_ge` — the Lennard-Jones pair term is bounded below by
    the well depth `−B²/(4A)` (complete-the-square / AM-GM);
  * `coulombPairEnergy_nonneg` — the Coulomb part is nonnegative for
    like-signed charges;
  * `torsionTerm_le` — the torsion term lies in `[0, V_n]`;
  * `bondTerm_eq_zero`, `angleTerm_eq_zero`, `torsionTerm_eq_zero` —
    exact attainment of the per-term minimum at the reference bond
    length, reference angle, and the phase minimum `cos(nφ−γ) = −1`;
  * `stericEnergy_congr` — the steric energy depends only on the nuclear
    coordinates (no electronic degrees of freedom are represented);
  * `nonbondedEnergy_ge` and `nonbondedEnergy_empty` — the nonbonded sum
    over allowed pairs is bounded below by the sum of the per-pair well
    depths, and vanishes when every pair is excluded.

  No physical premise beyond the card's definitions is used here; the
  parameter sign conventions enter only through the `ForceField` fields.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

namespace MM

variable {ι : Type*} (ff : ForceField ι) (x : Pos ι)

/-! ## Nonnegativity of the bonded and torsional terms -/

/-- 谐振键伸缩项非负（中文）：`½ k_r (r − r₀)² ≥ 0`，由 `k_r > 0` 与平方非负。

The harmonic bond-stretching term is nonnegative: `½ k_r (r − r₀)² ≥ 0`,
by `k_r > 0` (a `ForceField` field) and nonnegativity of squares. -/
theorem bondTerm_nonneg (b : ι × ι) : 0 ≤ bondTerm ff x b := by
  refine mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (ff.bondK_pos b))) ?_
  exact sq_nonneg _

/-- 谐振键角弯曲项非负（中文）：`½ k_θ (θ − θ₀)² ≥ 0`，由 `k_θ > 0` 与平方非负。

The harmonic angle-bending term is nonnegative: `½ k_θ (θ − θ₀)² ≥ 0`,
by `k_θ > 0` and nonnegativity of squares. -/
theorem angleTerm_nonneg (a : ι × ι × ι) : 0 ≤ angleTerm ff x a := by
  refine mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (ff.angleK_pos a))) ?_
  exact sq_nonneg _

/-- 余弦扭转项非负（中文）：`1 + cos ≥ 0`，故 `(V_n/2)[1 + cos(nφ − γ)] ≥ 0`。

The cosine torsional term is nonnegative: `1 + cos ≥ 0`, so
`(V_n/2)[1 + cos(nφ − γ)] ≥ 0` for `V_n ≥ 0`. -/
theorem torsionTerm_nonneg (t : ι × ι × ι × ι) : 0 ≤ torsionTerm ff x t := by
  refine mul_nonneg (div_nonneg (ff.Vn_nonneg t) (by norm_num)) ?_
  have := Real.neg_one_le_cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t)
  linarith

/-- 扭转项上界（中文）：`(V_n/2)[1 + cos(nφ − γ)] ≤ V_n`，由 `cos ≤ 1`。

Upper bound on the torsion term: `(V_n/2)[1 + cos(nφ − γ)] ≤ V_n`,
by `cos ≤ 1`. -/
theorem torsionTerm_le (t : ι × ι × ι × ι) : torsionTerm ff x t ≤ ff.Vn t := by
  have h2 : 1 + Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) ≤ 2 := by
    have := Real.cos_le_one ((ff.period t : ℝ) * torsionAngle x t - ff.phase t)
    linarith
  calc torsionTerm ff x t
      = ff.Vn t / 2 * (1 + Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t)) :=
        rfl
    _ ≤ ff.Vn t / 2 * 2 :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (ff.Vn_nonneg t) (by norm_num))
    _ = ff.Vn t := by ring

/-! ## The Lennard-Jones well depth -/

/-- LJ 对势下界（中文）：`A/r^12 − B/r^6 ≥ −B²/(4A)`。代数恒等式
`A u² − B u = A (u − B/(2A))² − B²/(4A)`（`u = r⁻⁶`，`A > 0` 来自力场字段）
给出完全平方非负性；`r = 0` 时按 Lean 的 `0/0 = 0` 约定 LJ 部分为 `0`，
不等式仍成立。

Lower bound for the Lennard-Jones pair term: `A/r^12 − B/r^6 ≥ −B²/(4A)`.
The algebraic identity `A u² − B u = A (u − B/(2A))² − B²/(4A)` with
`u = r⁻⁶` (and `A > 0` from the force field field) gives a complete
square; at `r = 0` the Lean convention `0/0 = 0` makes the LJ part `0`
and the inequality still holds. -/
theorem ljPairEnergy_ge (p : ι × ι) :
    -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ ljPairEnergy ff x p := by
  have hA : 0 < ff.ljA p := ff.ljA_pos p
  by_cases h0 : dist (x p.1) (x p.2) = 0
  · have hz : ljPairEnergy ff x p = 0 := by simp [ljPairEnergy, h0]
    have h3 : 0 ≤ (ff.ljB p) ^ 2 / (4 * ff.ljA p) :=
      div_nonneg (sq_nonneg (ff.ljB p)) (by positivity)
    rw [hz]
    exact neg_nonpos.mpr h3
  · have hd : 0 < dist (x p.1) (x p.2) := dist_pos.mpr (dist_ne_zero.mp h0)
    have hd6 : 0 < dist (x p.1) (x p.2) ^ 6 := pow_pos hd 6
    have hsplit : ljPairEnergy ff x p
        = ff.ljA p * (dist (x p.1) (x p.2) ^ 6)⁻¹ * (dist (x p.1) (x p.2) ^ 6)⁻¹
          - ff.ljB p * (dist (x p.1) (x p.2) ^ 6)⁻¹ := by
      rw [ljPairEnergy]
      have h12 : dist (x p.1) (x p.2) ^ 12
          = dist (x p.1) (x p.2) ^ 6 * dist (x p.1) (x p.2) ^ 6 := by ring
      rw [h12]
      field_simp
    have key : ff.ljA p * (dist (x p.1) (x p.2) ^ 6)⁻¹ * (dist (x p.1) (x p.2) ^ 6)⁻¹
        - ff.ljB p * (dist (x p.1) (x p.2) ^ 6)⁻¹
        = ff.ljA p * ((dist (x p.1) (x p.2) ^ 6)⁻¹ - ff.ljB p / (2 * ff.ljA p)) ^ 2
          - (ff.ljB p) ^ 2 / (4 * ff.ljA p) := by
      field_simp
      ring
    have hsquare : 0 ≤ ff.ljA p * ((dist (x p.1) (x p.2) ^ 6)⁻¹
        - ff.ljB p / (2 * ff.ljA p)) ^ 2 :=
      mul_nonneg hA.le (sq_nonneg _)
    rw [hsplit, key]
    exact le_add_of_nonneg_left hsquare

/-- LJ 对势在井底取值（中文）：若 `r^6 = 2A/B`，则 `A/r^12 − B/r^6 = −B²/(4A)`。

The Lennard-Jones pair term attains its well depth: if `r^6 = 2A/B`, then
`A/r^12 − B/r^6 = −B²/(4A)`. -/
theorem ljPairEnergy_eq_of_dist_pow_six_eq (p : ι × ι) (hb : 0 < ff.ljB p)
    (h : dist (x p.1) (x p.2) ^ 6 = 2 * ff.ljA p / ff.ljB p) :
    ljPairEnergy ff x p = -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
  have hA : 0 < ff.ljA p := ff.ljA_pos p
  have hd6ne : dist (x p.1) (x p.2) ^ 6 ≠ 0 := by
    rw [h]
    exact div_ne_zero (by positivity) (by positivity)
  have hd : dist (x p.1) (x p.2) ≠ 0 := fun hz => hd6ne (by simp [hz])
  have h12 : dist (x p.1) (x p.2) ^ 12
      = dist (x p.1) (x p.2) ^ 6 * dist (x p.1) (x p.2) ^ 6 := by ring
  rw [ljPairEnergy, h12, h]
  field_simp
  ring

/-! ## The Coulomb part -/

/-- 库仑项非负（中文）：同号（或零）电荷 `0 ≤ q_i q_j` 时，
`q_i q_j/(4πε₀ r) ≥ 0`；`r = 0` 时依约定为 `0`。

The Coulomb part is nonnegative for like-signed charges `0 ≤ q_i q_j`:
`q_i q_j/(4πε₀ r) ≥ 0`; at `r = 0` the convention makes it `0`. -/
theorem coulombPairEnergy_nonneg (p : ι × ι) (h : 0 ≤ ff.q p.1 * ff.q p.2) :
    0 ≤ coulombPairEnergy ff x p := by
  by_cases h0 : dist (x p.1) (x p.2) = 0
  · simp [coulombPairEnergy, h0]
  · have hpi : 0 < Real.pi := Real.pi_pos
    have he : 0 < ff.epsilon0 := ff.epsilon0_pos
    have hd : 0 < dist (x p.1) (x p.2) := dist_pos.mpr (dist_ne_zero.mp h0)
    refine div_nonneg h ?_
    have h41 : (0:ℝ) < 4 * Real.pi := by positivity
    have h42 : (0:ℝ) < 4 * Real.pi * ff.epsilon0 := mul_pos h41 he
    exact le_of_lt (mul_pos h42 hd)

/-- 非键对势下界（中文）：同号电荷下 `A/r^12 − B/r^6 + q_iq_j/(4πε₀r) ≥ −B²/(4A)`。

Lower bound for the nonbonded pair energy with like-signed charges:
`A/r^12 − B/r^6 + q_iq_j/(4πε₀r) ≥ −B²/(4A)`. -/
theorem nonbondedPairEnergy_ge (p : ι × ι) (h : 0 ≤ ff.q p.1 * ff.q p.2) :
    -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ nonbondedPairEnergy ff x p := by
  have h1 : -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ ljPairEnergy ff x p := ljPairEnergy_ge ff x p
  have h2 : 0 ≤ coulombPairEnergy ff x p := coulombPairEnergy_nonneg ff x p h
  exact h1.trans (le_add_of_nonneg_right h2)

/-! ## Exact attainment of the per-term minima -/

/-- 键伸缩项在参考键长处取零（中文）：`r = r₀` 时键项为 `0`。

The bond term vanishes exactly at the reference bond length: if
`r = r₀` then the bond term is `0`. -/
theorem bondTerm_eq_zero (b : ι × ι)
    (h : dist (x b.1) (x b.2) = ff.bondR0 b) : bondTerm ff x b = 0 := by
  simp [bondTerm, h]

/-- 键角项在参考键角处取零（中文）：`θ = θ₀` 时角项为 `0`。

The angle term vanishes exactly at the reference angle: if `θ = θ₀`
then the angle term is `0`. -/
theorem angleTerm_eq_zero (a : ι × ι × ι)
    (h : bondAngle x a = ff.angleT0 a) : angleTerm ff x a = 0 := by
  simp [angleTerm, h]

/-- 扭转项在相位极小处取零（中文）：`cos(nφ − γ) = −1` 时扭转项为 `0`。

The torsion term vanishes exactly at the phase minimum: if
`cos(nφ − γ) = −1` then the torsion term is `0`. -/
theorem torsionTerm_eq_zero (t : ι × ι × ι × ι)
    (h : Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) = -1) :
    torsionTerm ff x t = 0 := by
  simp [torsionTerm, h]

/-! ## Sums of the term classes -/

/-- 键能量和非负（中文）。The bond energy sum is nonnegative. -/
theorem bondEnergy_nonneg : 0 ≤ bondEnergy ff x :=
  Finset.sum_nonneg (fun b _ => bondTerm_nonneg ff x b)

/-- 角能量和非负（中文）。The angle energy sum is nonnegative. -/
theorem angleEnergy_nonneg : 0 ≤ angleEnergy ff x :=
  Finset.sum_nonneg (fun a _ => angleTerm_nonneg ff x a)

/-- 扭转能量和非负（中文）。The torsion energy sum is nonnegative. -/
theorem torsionEnergy_nonneg : 0 ≤ torsionEnergy ff x :=
  Finset.sum_nonneg (fun t _ => torsionTerm_nonneg ff x t)

/-- 非键能量和被井深之和下界（中文）：同号电荷时
`−∑_p B²/(4A) ≤ 非键能量和`。

The nonbonded energy sum is bounded below by the sum of the well depths,
for like-signed charges: `−∑_p B²/(4A) ≤ nonbondedEnergy ff x`. -/
theorem nonbondedEnergy_ge (h : ∀ p ∈ ff.nonbonded, 0 ≤ ff.q p.1 * ff.q p.2) :
    -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ nonbondedEnergy ff x := by
  have : ∀ p ∈ ff.nonbonded,
      -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ nonbondedPairEnergy ff x p :=
    fun p hp => nonbondedPairEnergy_ge ff x p (h p hp)
  calc -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p))
      = ∑ p ∈ ff.nonbonded, -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) :=
        (Finset.sum_neg_distrib (fun p => (ff.ljB p) ^ 2 / (4 * ff.ljA p))).symm
    _ ≤ nonbondedEnergy ff x := Finset.sum_le_sum this

/-- 全部排除时非键能量为零（中文）：`nonbonded = ∅` 则非键和为 `0`——被
排除的原子对不贡献能量，即卡片所称「仅对非键排除规则所允许原子对计算」。

The nonbonded energy vanishes when every pair is excluded
(`nonbonded = ∅`): excluded pairs contribute nothing, i.e. the card's
nonbonded terms are counted only for pairs allowed by the exclusion
rules. -/
theorem nonbondedEnergy_empty (h : ff.nonbonded = ∅) : nonbondedEnergy ff x = 0 := by
  simp [nonbondedEnergy, h]

/-! ## Dependence on the nuclear coordinates only -/

/-- 位阻能仅依赖核坐标（中文）：若两构型每个原子位置相同，则位阻能相同。
这是卡片「不显式处理电子自由度」的形式化对应：`V` 只是核坐标的函数。

The steric energy depends on the nuclear coordinates only: identical
atomic positions give identical steric energies.  This is the formal
counterpart of the card's claim that no electronic degrees of freedom
are treated explicitly — `V` is a function of the nuclear coordinates
alone. -/
theorem stericEnergy_congr {y : Pos ι} (h : ∀ i, x i = y i) :
    stericEnergy ff x = stericEnergy ff y := by
  have he : x = y := funext h
  subst he
  rfl

end MM
