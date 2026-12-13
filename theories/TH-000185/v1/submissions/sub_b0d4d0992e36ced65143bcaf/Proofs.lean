/-
MORSE 证明层：曲率-频率一致、两种能量显示一致、能级间距公式、`λ = 1/(2x_e)` 参数恒等式，
以及束缚能级集合的有限性。
-/
import Statements
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option linter.unusedTactic false

namespace MORSE

open ChemLean.Kernel

noncomputable section

/-- 指数参数 `a (r - r_e)` 无量纲：`a` 以 `m⁻¹`、`r` 以 `m` 计。 -/
theorem exponent_argument_dimensionless :
    Dimension.pow Dimension.length (-1) + Dimension.length = Dimension.dimensionless := by
  decide

/-- 能量量纲确为 `M L² T⁻²`。 -/
theorem energy_dimension_eq :
    Dimension.mass + Dimension.pow Dimension.length (2 : ℤ) + Dimension.pow Dimension.time (-2)
      = energyDimension := rfl

/-- 角频率量纲确为 `T⁻¹`。 -/
theorem angular_frequency_dimension_eq :
    Dimension.pow Dimension.time (-1) = angularFrequencyDimension := rfl

/-- `(ω₀)² = 2 D_e a² / μ`。 -/
theorem omega0_sq {De a mu : ℝ} (hDe : 0 < De) (hmu : 0 < mu) (ha : 0 < a) :
    (omega0 De a mu) ^ 2 = 2 * De * a ^ 2 / mu := by
  unfold omega0
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  try ring

/-- 势阱曲率与谐振频率一致：`½ μ ω₀² = D_e a²`。 -/
theorem curvature_eq (De a mu : ℝ) (hDe : 0 < De) (hmu : 0 < mu) (ha : 0 < a) :
    curvatureStatement De a mu := by
  unfold curvatureStatement
  rw [omega0_sq hDe hmu ha]
  field_simp
  try ring

/-- 两种能量显示给出同一 `ε_v`。 -/
theorem forms_agree {hbar omega De : ℝ} (hh : 0 < hbar) (hDe : 0 < De) (v : ℕ) :
    formsAgreeStatement hbar omega De v := by
  unfold formsAgreeStatement epsMorse epsPlanck planckConstant nu0 anharmonicity
  field_simp
  try ring

/-- 相邻能级间距公式。 -/
theorem spacing_eq {hbar omega De : ℝ} (hDe : 0 < De) (v : ℕ) :
    spacingStatement hbar omega De v := by
  unfold spacingStatement epsMorse spacing anharmonicity
  push_cast
  field_simp
  try ring

/-- `√(2 μ D_e) · √(2 D_e / μ) = 2 D_e`。 -/
theorem sqrt_prod {mu De : ℝ} (hmu : 0 < mu) (hDe : 0 < De) :
    Real.sqrt (2 * mu * De) * Real.sqrt (2 * De / mu) = 2 * De := by
  have hmul : Real.sqrt ((2 * mu * De) * (2 * De / mu))
      = Real.sqrt (2 * mu * De) * Real.sqrt (2 * De / mu) :=
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * mu * De) (2 * De / mu)
  rw [← hmul]
  have harg : (2 * mu * De) * (2 * De / mu) = (2 * De) ^ 2 := by
    field_simp
  rw [harg]
  exact Real.sqrt_sq (by positivity)

/-- `1 / (2 x_e) = 2 D_e / (ħ ω)`。 -/
theorem inv_two_anharmonicity {hbar omega De : ℝ} (hDe : 0 < De)
    (homega : omega ≠ 0) (hh : hbar ≠ 0) :
    1 / (2 * anharmonicity hbar omega De) = 2 * De / (hbar * omega) := by
  unfold anharmonicity
  field_simp
  norm_num

/-- 参数恒等式 `λ = 1 / (2 x_e)`。 -/
theorem lambda_eq {mu De a hbar : ℝ} (hmu : 0 < mu) (hDe : 0 < De) (ha : 0 < a)
    (hh : 0 < hbar) :
    lambdaStatement mu De a hbar (omega0 De a mu) := by
  unfold lambdaStatement lambdaParam omega0
  set s := Real.sqrt (2 * De / mu) with hsdef
  have hs : s ≠ 0 := by
    rw [hsdef]
    positivity
  have hprod : Real.sqrt (2 * mu * De) * s = 2 * De := by
    simpa [hsdef] using sqrt_prod hmu hDe
  rw [inv_two_anharmonicity hDe (by positivity : a * s ≠ 0) (ne_of_gt hh)]
  rw [← hprod]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- 束缚能级构成有限集合。 -/
theorem boundSet_finite {lam : ℝ} : finitenessStatement lam := by
  unfold finitenessStatement boundSet
  obtain ⟨N, hN⟩ := exists_nat_ge lam
  refine ⟨N + 1, fun k hk => ?_⟩
  simp only [Set.mem_ofPred_eq] at hk
  have h1 : (k : ℝ) + 1 / 2 < (N : ℝ) := lt_of_lt_of_le hk hN
  have h2 : (k : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

/-- 平衡位置处势能为零。 -/
theorem morsePotential_at_equilibrium (De a re : ℝ) :
    morsePotential De a re re = 0 := by
  unfold morsePotential
  simp

/-- 平移坐标后 `V(r_e + x) = D_e (1 - e^{-a x})^2`：二阶展开的起点。 -/
theorem morsePotential_shift (De a re x : ℝ) :
    morsePotential De a re (re + x) = De * (1 - Real.exp (-(a * x))) ^ 2 := by
  unfold morsePotential
  rw [add_sub_cancel_left]

/-- 主命题。 -/
theorem Result_proof (De a mu re hbar : ℝ) (v : ℕ) : Result De a mu re hbar v := by
  intro hDe hmu ha hh hre
  refine ⟨curvature_eq De a mu hDe hmu ha, forms_agree hh hDe v, spacing_eq hDe v,
    lambda_eq hmu hDe ha hh, boundSet_finite⟩

/-- 具体见证：`D_e = 1/2, μ = 1, a = 1, ħ = 1` 给出 `ω₀ = 1`、`x_e = 1/2`、`λ = 1`，
只有 `v = 0` 是束缚态，且 `ε₀ = ε₁ = 3/8`（间距为零）。 -/
theorem witness :
    epsMorse 1 (omega0 (1 / 2) 1 1) (1 / 2) 0 = 3 / 8 ∧
    epsMorse 1 (omega0 (1 / 2) 1 1) (1 / 2) 1 = 3 / 8 ∧
    lambdaParam 1 (1 / 2) 1 1 = 1 ∧
    (∀ k : ℕ, k ∈ boundSet (lambdaParam 1 (1 / 2) 1 1) → k = 0) := by
  have hw : omega0 (1 / 2) 1 1 = 1 := by
    unfold omega0
    norm_num [Real.sqrt_one]
  have hl : lambdaParam 1 (1 / 2) 1 1 = 1 := by
    unfold lambdaParam
    norm_num [Real.sqrt_one]
  refine ⟨?_, ?_, hl, ?_⟩
  · unfold epsMorse
    rw [hw]
    norm_num
  · unfold epsMorse
    rw [hw]
    norm_num
  · intro k hk
    simp only [boundSet, Set.mem_ofPred_eq] at hk
    rw [hl] at hk
    have hk1 : (k : ℝ) < 1 := by linarith
    have : k < 1 := by exact_mod_cast hk1
    omega

end
