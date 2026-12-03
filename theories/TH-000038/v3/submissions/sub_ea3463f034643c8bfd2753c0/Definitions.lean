/-
  ChemRelation — definitions for the formal relation between
  TH-000038 Stern–Volmer Quenching (Stern–Volmer 猝灭理论) and
  TH-000101 Kramers–Kronig Causal Optical-Response Relations
  (Kramers–Kronig 因果光学响应关系).

  Relation task / 关系任务: explore, inside an explicit candidate space fixed by
  the two accepted formal interfaces, whether the Stern–Volmer quenching law and
  the Kramers–Kronig causal-response relations stand in a strict provable
  relation.

  What is compared / 比较对象:
  * left  (TH-000038): `SternVolmer.totalDecayRate`,
    `SternVolmer.lifetimeRatio`, `SternVolmer.sternVolmerConstant`,
    `SternVolmer.sternVolmerRatio`, and the accepted main identity
    `SternVolmer.sternVolmer_ratio_eq` / reading
    `SternVolmer.sternVolmer_lifetime_ratio_eq`;
  * right (TH-000101): `KKR.Susceptibility`, `KKR.ConjugateSymmetry`,
    `KKR.EvenDispersion`, `KKR.OddAbsorption`, `KKR.BoundedUpperHalfPlane`,
    `KKR.CausalAnalyticData`, and the accepted structural result
    `KKR.kramers_kronig_sector_split`.

  Bridge / 桥: dynamic quenching changes the excited-state total decay rate
  `Γ(q) = k0 + kq*q`.  The single-pole (Debye/Lorentzian) causal response with
  linewidth `Γ` has the susceptibility
  `χ_Γ(ω) = 1/(Γ - iω)`, dispersion `χ'_Γ(ω) = Γ/(Γ²+ω²)` and absorption
  `χ''_Γ(ω) = ω/(Γ²+ω²)`.  The formal bridge `LorentzBridge` identifies the
  right-side linewidth with the left-side total decay rate.  It is an explicit
  `Prop` structure passed as a hypothesis to every theorem that needs it; it is
  NOT an axiom and it is NOT asserted as a physical identity of the two theories.

  Two candidate mappings are distinguished / 区分两种候选映射:
  1. *Direct frequency embedding*: identify the quencher concentration `q` with
     the angular frequency `ω` and the Stern–Volmer ratio with the dispersion
     part `χ'`.  This candidate is refuted in `Proofs.lean`
     (`no_KKR_dispersion_of_nontrivial_SV`): a nonconstant affine function is not
     even, while the right interface proves `χ'` even under conjugate symmetry.
  2. *Linewidth embedding* (used by the main result): keep `q` as a concentration
     and map the *total decay rate* `Γ(q)` to the linewidth of a causal
     single-pole response.  This is dimensionally consistent (both are s⁻¹) and
     is the bridge spelled out by `LorentzBridge`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.  No
  blanket `import Mathlib`; only the analytic modules needed for the Lorentzian
  response are imported.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

namespace ChemRelation

open SternVolmer

noncomputable section

/-! ## The causal single-pole response with linewidth `Γ` -/

/-- 单极点响应函数（中文）：`χ_Γ(z) = 1/(Γ - iz)`，其中 `Γ` 为线宽。

Single-pole response function: `χ_Γ(z) = 1/(Γ - iz)`, with linewidth `Γ`. -/
def lorentzChi (Γ : ℝ) : ℂ → ℂ :=
  fun z => (1 : ℂ) / ((Γ : ℂ) - Complex.I * z)

/-- 单极点色散分量（中文）：实频处 `χ'_Γ(ω) = Γ/(Γ²+ω²)`。

Dispersion part of the single-pole response on real frequencies:
`χ'_Γ(ω) = Γ/(Γ²+ω²)`. -/
def lorentzDispersion (Γ : ℝ) : ℝ → ℝ :=
  fun ω => Γ / (Γ ^ 2 + ω ^ 2)

/-- 单极点吸收分量（中文）：实频处 `χ''_Γ(ω) = ω/(Γ²+ω²)`。

Absorption part of the single-pole response on real frequencies:
`χ''_Γ(ω) = ω/(Γ²+ω²)`. -/
def lorentzAbsorption (Γ : ℝ) : ℝ → ℝ :=
  fun ω => ω / (Γ ^ 2 + ω ^ 2)

/-- 单极点（Debye/Lorentzian）因果光学响应（中文）：线宽为 `Γ > 0` 的
响应函数 `χ_Γ(ω) = 1/(Γ - iω)`，实频处分解为色散
`χ'_Γ(ω) = Γ/(Γ²+ω²)` 与吸收 `χ''_Γ(ω) = ω/(Γ²+ω²)`。该响应在上半
复频平面解析、有界，并沿实轴无穷远衰减；其色散部分为偶函数、吸收部分为
奇函数。

Single-pole (Debye/Lorentzian) causal optical response with linewidth
`Γ > 0`: `χ_Γ(ω) = 1/(Γ - iω)`, decomposed on real frequencies into the
dispersion `χ'_Γ(ω) = Γ/(Γ²+ω²)` and the absorption `χ''_Γ(ω) = ω/(Γ²+ω²)`.
The response is analytic and bounded in the upper complex half-plane, decays
along the real axis, has even dispersion and odd absorption. -/
def lorentzSusceptibility (Γ : ℝ) (hΓ : 0 < Γ) : KKR.Susceptibility where
  chi := lorentzChi Γ
  chi_re := lorentzDispersion Γ
  chi_im := lorentzAbsorption Γ
  chi_ofReal := by
    intro ω
    show lorentzChi Γ (ω : ℂ)
      = (lorentzDispersion Γ ω : ℂ) + Complex.I * (lorentzAbsorption Γ ω : ℂ)
    unfold lorentzChi lorentzDispersion lorentzAbsorption
    have hden : (Γ : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, zero_mul, one_mul, Complex.zero_re] at hre
      nlinarith
    have hpos : (0 : ℝ) < Γ ^ 2 + ω ^ 2 := by positivity
    have hd : ((Γ ^ 2 + ω ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hpos)
    rw [div_eq_iff hden]
    push_cast
    push_cast at hd
    field_simp [hd]
    ring_nf
    simp [Complex.I_mul_I]

/-- 静态色散（中文）：单极点响应在零频处的色散值 `χ'_Γ(0) = 1/Γ`
（闭式写法）。`staticDispersion_eq_chi_re_zero` 把它与
`lorentzSusceptibility` 的 `chi_re 0` 等同。

Static dispersion: the zero-frequency dispersion value `χ'_Γ(0) = 1/Γ` of the
single-pole response, in closed form.  `staticDispersion_eq_chi_re_zero`
identifies it with `chi_re 0` of `lorentzSusceptibility`. -/
def staticDispersion (Γ : ℝ) : ℝ :=
  lorentzDispersion Γ 0

/-- 静态色散比（中文）：`χ'_{k0}(0) / χ'_{Γ(q)}(0)`，即本征衰变率 `k0`
与总衰变率 `k0 + kq*q` 两个单极点响应的零频色散之比。

Ratio of static dispersions: `χ'_{k0}(0) / χ'_{Γ(q)}(0)`, the ratio of the
zero-frequency dispersions of the two single-pole responses with linewidths
`k0` and `k0 + kq*q`. -/
def staticDispersionRatio (k0 kq q : ℝ) : ℝ :=
  staticDispersion k0 / staticDispersion (SternVolmer.totalDecayRate k0 kq q)

/-- 单极点线宽桥前提（中文）：本征衰变率为正 `0 < k0`、猝灭剂浓度非负
`0 ≤ q`、响应线宽为正 `0 < Γ`，且线宽等于左端总衰变率
`Γ = k0 + kq*q`。该结构是作为显式假设传入的 `Prop`，不是公理；它把左端
的寿命/衰变率参数与右端因果响应的线宽参数对应起来（两者单位均为 s⁻¹）。

Bridge premise for the single-pole linewidth identification: positive
intrinsic decay rate `0 < k0`, nonnegative quencher concentration `0 ≤ q`,
positive response linewidth `0 < Γ`, and the linewidth equals the left
endpoint's total decay rate, `Γ = k0 + kq*q`.  This is a `Prop` structure
passed as an explicit hypothesis, not an axiom; it matches the left
endpoint's lifetime/decay-rate parameters with the right endpoint's causal
response linewidth (both in s⁻¹). -/
structure LorentzBridge (k0 kq q Γ : ℝ) : Prop where
  /-- 本征衰变率为正 / positive intrinsic decay rate. -/
  k0_pos : 0 < k0
  /-- 猝灭剂浓度非负 / nonnegative quencher concentration. -/
  q_nonneg : 0 ≤ q
  /-- 响应线宽为正 / positive response linewidth. -/
  Γ_pos : 0 < Γ
  /-- 线宽识别：`Γ = Γ(q) = k0 + kq*q` / linewidth identification. -/
  linewidth_eq : Γ = SternVolmer.totalDecayRate k0 kq q

/-! ## Even/odd sector decomposition of the Stern–Volmer line -/

/-- Stern–Volmer 直线关于猝灭剂浓度反演的偶部分（中文）：
`(r(q) + r(-q))/2`，其中 `r(q) = I0/I`。

Even part of the Stern–Volmer line under `q ↦ -q`:
`(r(q) + r(-q))/2` with `r(q) = I0/I`. -/
def svEvenPart (k0 kq q : ℝ) : ℝ :=
  (SternVolmer.sternVolmerRatio k0 kq q
    + SternVolmer.sternVolmerRatio k0 kq (-q)) / 2

/-- Stern–Volmer 直线关于猝灭剂浓度反演的奇部分（中文）：
`(r(q) - r(-q))/2`。

Odd part of the Stern–Volmer line under `q ↦ -q`: `(r(q) - r(-q))/2`. -/
def svOddPart (k0 kq q : ℝ) : ℝ :=
  (SternVolmer.sternVolmerRatio k0 kq q
    - SternVolmer.sternVolmerRatio k0 kq (-q)) / 2

end

end ChemRelation
