/-
  Proofs of the Stern–Volmer ⟷ Franck–Condon relation.

  Stern–Volmer ⟷ Franck–Condon 关系的证明。
-/
import Statements

noncomputable section

namespace ChemRelation

/-- ① 仿射律直接来自左理论的 `sternVolmer_ratio_eq`。

    ① The affine law is the left theory's `sternVolmer_ratio_eq`. -/
theorem affineLaw_proof (k0 kq q : ℝ) (hk0 : k0 ≠ 0) : affineLaw k0 kq q :=
  SternVolmer.sternVolmer_ratio_eq k0 kq q hk0

/-- ② 右理论的零次权重：`P_0 = e^{-S} · S⁰/0! = e^{-S}`。

    ② The right theory's zeroth weight: `P_0 = e^{-S} · S⁰/0! = e^{-S}`. -/
theorem poissonZero_proof (S : ℝ) : FCPOIS.fcIntensity S 0 = Real.exp (-S) := by
  unfold FCPOIS.fcIntensity
  norm_num

theorem poissonZero_proof' (k0 kq q : ℝ) : poissonZero k0 kq q :=
  poissonZero_proof _

/-- ③ 一阶界：`1 + x ≤ eˣ`。

    ③ First-order bound: `1 + x ≤ eˣ`. -/
theorem firstOrderBound_proof (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    firstOrderBound k0 kq q := by
  unfold firstOrderBound survivalRatio
  rw [SternVolmer.sternVolmer_ratio_eq k0 kq q hk0]
  have h := Real.add_one_le_exp (SternVolmer.sternVolmerConstant k0 kq * q)
  linarith

/-- ④ 紧性：`1 + x = eˣ` 只在 `x = 0` 时成立。

    ④ Sharpness: `1 + x = eˣ` only for `x = 0`. -/
theorem sharpness_proof (k0 kq q : ℝ) (hk0 : k0 ≠ 0) : sharpness k0 kq q := by
  have hratio := SternVolmer.sternVolmer_ratio_eq k0 kq q hk0
  unfold sharpness survivalRatio
  rw [hratio]
  constructor
  · intro h
    by_contra hx
    have hlt := Real.add_one_lt_exp hx
    linarith
  · intro hx
    rw [hx, Real.exp_zero]
    ring

/-- 主命题。

    The main proposition. -/
theorem Result_proof (k0 kq q : ℝ) : Result k0 kq q := by
  intro hk0
  exact ⟨affineLaw_proof k0 kq q hk0, poissonZero_proof' k0 kq q,
    firstOrderBound_proof k0 kq q hk0, sharpness_proof k0 kq q hk0⟩

/-- 见证：`k₀ = 2`、`k_q = 3`、`q = 4` 时 `I₀/I = 7`、`K_SV = 3/2`、期望
    猝灭数 `6`，故 `7 < e⁶`；`q = 0` 时两者相等。

    Witness: with `k₀ = 2`, `k_q = 3`, `q = 4` one has `I₀/I = 7`, `K_SV = 3/2`
    and expected quencher count `6`, hence `7 < e⁶`; at `q = 0` both agree. -/
theorem witness : witnessStatement := by
  have h6 : (3 : ℝ) / 2 * 4 = 6 := by norm_num
  refine ⟨SternVolmer.Examples.exampleRatio_four, SternVolmer.Examples.exampleConstant, ?_, ?_, ?_⟩
  · unfold poissonWeightZero
    rw [SternVolmer.Examples.exampleConstant, h6]
    exact poissonZero_proof 6
  · have h := Real.add_one_lt_exp (x := (6 : ℝ)) (by norm_num)
    rw [SternVolmer.Examples.exampleRatio_four]
    unfold survivalRatio
    rw [SternVolmer.Examples.exampleConstant, h6]
    linarith
  · rw [SternVolmer.Examples.exampleIntercept]
    unfold survivalRatio
    rw [SternVolmer.Examples.exampleConstant]
    norm_num

end ChemRelation
