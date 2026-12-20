/-
  Proofs/LeftInterface.lean — interface copy of the accepted LEFT formalization.

  Source provenance:
    theory_no:     TH-000185
    version:       1
    submission_id: sub_b0d4d0992e36ced65143bcaf
    repo_path:     theories/TH-000185/v1/submissions/sub_b0d4d0992e36ced65143bcaf
    repo_commit:   e454e46ef5bb14979a6deb7e2750257d6a2ad423

  The declarations of the accepted formalization are copied verbatim from its
  `Definitions.lean`, `Statements.lean`, `Proofs.lean` and `Theory.lean` modules;
  only the `import` lines are hoisted to the top of this file. Declaration names,
  signatures and proofs are unchanged (namespace `MORSE`).
-/

import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic



/- ===== Copied from Definitions.lean ===== -/
/-
MORSE：Morse 振子能谱与非谐性能级间距。
MORSE: Morse oscillator energy spectrum and anharmonic level spacing.

本文件只放定义：Morse 势、谐振角频率、两种能量显示、非谐性常数、参数 λ、能级间距与束缚态指标集，
以及来自共享 kernel 的量纲/单位约定。
-/

namespace MORSE

open ChemLean.Kernel

noncomputable section

/-- Morse 势 `V(r) = D_e (1 - e^{-a (r - r_e)})^2`，`r > 0`。 -/
def morsePotential (De a re : ℝ) (r : ℝ) : ℝ :=
  De * (1 - Real.exp (-(a * (r - re)))) ^ 2

/-- 谐振角频率 `ω₀ = a √(2 D_e / μ)`，单位 `s⁻¹`。 -/
def omega0 (De a mu : ℝ) : ℝ := a * Real.sqrt (2 * De / mu)

/-- Planck 常量 `h = 2 π ħ`。 -/
def planckConstant (hbar : ℝ) : ℝ := 2 * Real.pi * hbar

/-- 谐振动频率 `ν₀ = ω₀ / (2 π)`，单位 Hz。 -/
def nu0 (omega : ℝ) : ℝ := omega / (2 * Real.pi)

/-- 无量纲非谐性常数 `x_e = ħ ω₀ / (4 D_e)`。 -/
def anharmonicity (hbar omega De : ℝ) : ℝ := hbar * omega / (4 * De)

/-- 相对势阱最低点的束缚能级，`ħ ω₀` 形式：
`ε_v = ħω₀(v + 1/2) - (ħω₀(v + 1/2))² / (4 D_e)`。 -/
def epsMorse (hbar omega De : ℝ) (v : ℕ) : ℝ :=
  hbar * omega * ((v : ℝ) + 1 / 2) - (hbar * omega * ((v : ℝ) + 1 / 2)) ^ 2 / (4 * De)

/-- 同一能级的 `h ν₀` 形式：
`ε_v = hν₀(v + 1/2) - hν₀ x_e (v + 1/2)²`。 -/
def epsPlanck (hbar omega De : ℝ) (v : ℕ) : ℝ :=
  planckConstant hbar * nu0 omega * ((v : ℝ) + 1 / 2)
    - planckConstant hbar * nu0 omega * anharmonicity hbar omega De * ((v : ℝ) + 1 / 2) ^ 2

/-- 参数 `λ = √(2 μ D_e) / (a ħ)`。 -/
def lambdaParam (mu De a hbar : ℝ) : ℝ :=
  Real.sqrt (2 * mu * De) / (a * hbar)

/-- 相邻束缚能级的间距 `ε_{v+1} - ε_v = ħω₀ (1 - 2 x_e (v + 1))`。 -/
def spacing (hbar omega De : ℝ) (v : ℕ) : ℝ :=
  hbar * omega * (1 - 2 * anharmonicity hbar omega De * ((v : ℝ) + 1))

/-- 束缚振动能级的指标集：`v + 1/2 < λ`。 -/
def boundSet (lam : ℝ) : Set ℕ := {v | (v : ℝ) + 1 / 2 < lam}

/-- 能量量纲 `M L² T⁻²`。 -/
def energyDimension : Dimension :=
  Dimension.mass + Dimension.pow Dimension.length (2 : ℤ) + Dimension.pow Dimension.time (-2)

/-- 角频率量纲 `T⁻¹`。 -/
def angularFrequencyDimension : Dimension := Dimension.pow Dimension.time (-1)

/-- 扩散/无能量单位的约定：能级以焦耳计。 -/
def energyConvention : QuantityConvention :=
  { symbol := "ε", unit := "J", reference := "potential minimum" }

/-- 角频率约定，单位 `s⁻¹`。 -/
def frequencyConvention : QuantityConvention :=
  { symbol := "ω0", unit := "s^-1", reference := "harmonic expansion at r_e" }

/-- 非谐性常数约定，无量纲。 -/
def anharmonicityConvention : QuantityConvention :=
  { symbol := "x_e", unit := "dimensionless", reference := "Morse anharmonicity" }

end

end MORSE -- close the namespace opened in this chunk


/- ===== Copied from Statements.lean ===== -/
/-
MORSE 命题层：把 Theory Card 的每条断言写成显式命题，主命题 `Result` 打包全部结论。
-/

namespace MORSE

open ChemLean.Kernel

noncomputable section

/-- 势阱曲率与谐振频率一致：`½ μ ω₀² = D_e a²`。 -/
def curvatureStatement (De a mu : ℝ) : Prop :=
  (1 / 2) * mu * (omega0 De a mu) ^ 2 = De * a ^ 2

/-- 两种能量显示一致：`ħω₀` 形式与 `hν₀` 形式给出同一 `ε_v`。 -/
def formsAgreeStatement (hbar omega De : ℝ) (v : ℕ) : Prop :=
  epsMorse hbar omega De v = epsPlanck hbar omega De v

/-- 相邻能级间距公式。 -/
def spacingStatement (hbar omega De : ℝ) (v : ℕ) : Prop :=
  epsMorse hbar omega De (v + 1) - epsMorse hbar omega De v = spacing hbar omega De v

/-- 参数恒等式 `λ = 1 / (2 x_e)`。 -/
def lambdaStatement (mu De a hbar omega : ℝ) : Prop :=
  lambdaParam mu De a hbar = 1 / (2 * anharmonicity hbar omega De)

/-- 束缚能级构成有限集合：存在上界 `N`，超过它的 `v` 都不是束缚态。 -/
def finitenessStatement (lam : ℝ) : Prop :=
  ∃ N : ℕ, ∀ v : ℕ, v ∈ boundSet lam → v < N

/-- 主命题：在物理参数为正时，Morse 振子的曲率、两种能量显示、能级间距、参数恒等式
与束缚能级的有限性同时成立。 -/
def Result (De a mu re hbar : ℝ) (v : ℕ) : Prop :=
  0 < De → 0 < mu → 0 < a → 0 < hbar → 0 < re →
    curvatureStatement De a mu ∧
    formsAgreeStatement hbar (omega0 De a mu) De v ∧
    spacingStatement hbar (omega0 De a mu) De v ∧
    lambdaStatement mu De a hbar (omega0 De a mu) ∧
    finitenessStatement (lambdaParam mu De a hbar)

end

end MORSE -- close the namespace opened in this chunk


/- ===== Copied from Proofs.lean ===== -/
/-
MORSE 证明层：曲率-频率一致、两种能量显示一致、能级间距公式、`λ = 1/(2x_e)` 参数恒等式，
以及束缚能级集合的有限性。
-/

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

end MORSE -- close the namespace opened in this chunk


/- ===== Copied from Theory.lean ===== -/
/-
MORSE 顶层：打包定理、摘要与公理自检入口。
-/

namespace MORSE

open ChemLean.Kernel

noncomputable section

/-- 打包：曲率-频率一致与两种能量显示一致同时成立。 -/
theorem composed_bundle (De a mu re hbar : ℝ) (v : ℕ)
    (hDe : 0 < De) (hmu : 0 < mu) (ha : 0 < a) (hh : 0 < hbar) (hre : 0 < re) :
    curvatureStatement De a mu ∧ formsAgreeStatement hbar (omega0 De a mu) De v := by
  have h := Result_proof De a mu re hbar v hDe hmu ha hh hre
  exact ⟨h.1, h.2.1⟩

/-- 理论摘要（双语）。 -/
def theory_summary : String :=
  "MORSE：Morse 势 V(r)=D_e(1-e^{-a(r-r_e)})^2 在 r_e 附近的二阶展开给出曲率 D_e a²，\
与谐振角频率 ω₀=a√(2D_e/μ) 满足 ½μω₀²=D_e a²；束缚能级 ε_v=ħω₀(v+½)-(ħω₀(v+½))²/(4D_e) \
与其 hν₀ 形式一致，相邻能级间距为 ħω₀(1-2x_e(v+1))，参数满足 λ=1/(2x_e)，满足 v+½<λ 的能级\
构成有限集合。 / MORSE: the quadratic term D_e a² of the Morse potential near r_e fixes the harmonic \
frequency ω₀=a√(2D_e/μ) via ½μω₀²=D_e a²; the bound energies ε_v=ħω₀(v+½)-(ħω₀(v+½))²/(4D_e) agree \
with their hν₀ form, successive spacings are ħω₀(1-2x_e(v+1)), the parameters satisfy λ=1/(2x_e), and \
the levels with v+½<λ form a finite set."

end

end MORSE -- close the namespace opened in this chunk
