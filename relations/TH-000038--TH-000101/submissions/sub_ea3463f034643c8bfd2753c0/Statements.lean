/-
  ChemRelation — statements of the formal relation between
  TH-000038 Stern–Volmer Quenching (Stern–Volmer 猝灭理论) and
  TH-000101 Kramers–Kronig Causal Optical-Response Relations
  (Kramers–Kronig 因果光学响应关系).

  Relation kind: `conditionalComposition`.
  Result status: `proved`.

  Primary declaration `ChemRelation.Result`.  Let `k0, kq, q, Γ` be real
  parameters related by the explicit bridge `LorentzBridge k0 kq q Γ`
  (`0 < k0`, `0 ≤ q`, `0 < Γ`, and `Γ = k0 + kq*q`).  Then:

  * the right endpoint's accepted primary identity is instantiated at
    `(k0, kq, q)`: `I0/I = 1 + K_SV*q` with `K_SV = kq/k0`;
  * the left endpoint's lifetime reading `τ0/τ(q)` equals the ratio of static
    dispersions `χ'_{k0}(0)/χ'_{Γ}(0)` of the single-pole causal responses with
    linewidths `k0` and `Γ = k0 + kq*q`;
  * the right endpoint's accepted structural result
    `KKR.kramers_kronig_sector_split` applies to the single-pole response with
    linewidth `Γ`: its dispersion is even, its absorption is odd, and it is
    bounded in the closed upper half-plane;
  * `staticDispersion Γ` is exactly `chi_re 0` of that response, so the ratio
    is a ratio of right-interface dispersion values.

  The bridge is a formal linewidth identification: the left endpoint's total
  decay rate (s⁻¹) is identified with the right endpoint's linewidth (s⁻¹).
  The theorem does NOT identify quencher concentration with frequency, does
  NOT derive the Stern–Volmer law from the Kramers–Kronig relations (or vice
  versa), and does NOT claim that the single-pole response satisfies the
  right endpoint's principal-value integral relations
  `KKR.BareKramersKronig` (see `report.json.premise_gaps`).

  Secondary results / 次要结果:
  * `ChemRelation.no_KKR_dispersion_of_nontrivial_SV` (from `Proofs.lean`)
    refutes the naive direct frequency embedding: a nonconstant affine line is
    not even, so a nontrivial Stern–Volmer ratio cannot be the dispersion part
    of a conjugate-symmetric Kramers–Kronig susceptibility;
  * `ChemRelation.svEvenPart_eq_one` / `ChemRelation.svOddPart_eq` show that the
    Stern–Volmer line splits into the even intercept sector `1` and the odd
    slope sector `K_SV*q`, matching the even/odd sector structure of the right
    endpoint (this is a structural analogy, not a functional identity).

  Non-triviality witnesses / 非平凡见证 are in `ChemRelation.Examples`:
  `demoBridge` (`k0 = 2`, `kq = 3`, `q = 4`, `Γ = 14`), `demo_Result`
  (`lifetimeRatio 2 3 4 = 7 = staticDispersion 2 / staticDispersion 14`), and
  the exclusion point `demo_bridge_needed` (with linewidth `1` instead of `14`
  the ratio is `1/2 ≠ 7`, so the linewidth identification is substantive).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

open SternVolmer

noncomputable section

/-- 主结果：单极点线宽桥下的条件组合（中文）。设 `k0, kq, q, Γ` 满足
`LorentzBridge k0 kq q Γ`（`0 < k0`、`0 ≤ q`、`0 < Γ` 且
`Γ = k0 + kq*q`）。则：

1. 左端接受的 Stern–Volmer 主恒等式在 `(k0,kq,q)` 处成立：
   `I0/I = 1 + K_SV*q`，`K_SV = kq/k0`；
2. 左端寿命读数 `τ0/τ(q)` 等于两个单极点因果响应（线宽 `k0` 与 `Γ`）的
   静态色散之比 `χ'_{k0}(0)/χ'_{Γ}(0)`；
3. 线宽识别 `Γ = k0 + kq*q`；
4. `staticDispersion Γ` 正是右端接口中该响应的 `chi_re 0`；
5. 右端接受的结构性结果 `KKR.kramers_kronig_sector_split` 适用于线宽为
   `Γ` 的单极点响应：色散为偶函数、吸收为奇函数、上半平面有界。

关系的成立以桥前提为条件；本定理不声称两种理论物理等价，也不声称
Stern–Volmer 定律可由 Kramers–Kronig 关系推出（或反之）。

Primary result: conditional composition under the single-pole linewidth
bridge.  Let `k0, kq, q, Γ` satisfy `LorentzBridge k0 kq q Γ` (`0 < k0`,
`0 ≤ q`, `0 < Γ`, and `Γ = k0 + kq*q`).  Then:

1. the left endpoint's accepted Stern–Volmer identity holds at `(k0,kq,q)`:
   `I0/I = 1 + K_SV*q` with `K_SV = kq/k0`;
2. the left endpoint's lifetime reading `τ0/τ(q)` equals the ratio of static
   dispersions `χ'_{k0}(0)/χ'_{Γ}(0)` of the single-pole causal responses with
   linewidths `k0` and `Γ`;
3. the linewidth identification `Γ = k0 + kq*q`;
4. `staticDispersion Γ` is exactly `chi_re 0` of that response in the right
   interface;
5. the right endpoint's accepted structural result
   `KKR.kramers_kronig_sector_split` applies to the response with linewidth
   `Γ`: even dispersion, odd absorption, and upper-half-plane boundedness.

The relation holds conditionally on the bridge premise; the theorem does not
claim that the two theories are physically equivalent, nor that the
Stern–Volmer law follows from the Kramers–Kronig relations (or conversely). -/
theorem Result (k0 kq q Γ : ℝ) (h : LorentzBridge k0 kq q Γ) :
    SternVolmer.sternVolmerRatio k0 kq q
        = 1 + SternVolmer.sternVolmerConstant k0 kq * q
      ∧ SternVolmer.lifetimeRatio k0 kq q
        = staticDispersion k0 / staticDispersion Γ
      ∧ Γ = SternVolmer.totalDecayRate k0 kq q
      ∧ staticDispersion Γ = (lorentzSusceptibility Γ h.Γ_pos).chi_re 0
      ∧ KKR.EvenDispersion (lorentzSusceptibility Γ h.Γ_pos)
      ∧ KKR.OddAbsorption (lorentzSusceptibility Γ h.Γ_pos)
      ∧ KKR.BoundedUpperHalfPlane (lorentzSusceptibility Γ h.Γ_pos).chi := by
  refine ⟨?_, ?_, h.linewidth_eq, ?_, ?_⟩
  · exact SternVolmer.sternVolmer_ratio_eq k0 kq q (ne_of_gt h.k0_pos)
  · rw [h.linewidth_eq]
    exact lifetimeRatio_eq_staticDispersionRatio k0 kq q h.k0_pos
      (h.linewidth_eq ▸ h.Γ_pos)
  · exact staticDispersion_eq_chi_re_zero Γ h.Γ_pos
  · exact KKR.kramers_kronig_sector_split (lorentzSusceptibility Γ h.Γ_pos)
      (lorentz_causal Γ h.Γ_pos) (lorentz_conj Γ h.Γ_pos)

/-! ## Concrete non-triviality witnesses -/

namespace Examples

/-- 见证桥前提（中文）：`k0 = 2`、`kq = 3`、`q = 4`、`Γ = 14 = 2 + 3*4`，
所有正性/非负性条件成立。该见证说明 `LorentzBridge` 可满足，主结果非空。

Bridge witness: `k0 = 2`, `kq = 3`, `q = 4`, `Γ = 14 = 2 + 3*4`, with all
positivity/nonnegativity conditions satisfied.  This shows that
`LorentzBridge` is satisfiable and the main result is non-vacuous. -/
theorem demoBridge : LorentzBridge 2 3 4 14 where
  k0_pos := by norm_num
  q_nonneg := by norm_num
  Γ_pos := by norm_num
  linewidth_eq := by norm_num [SternVolmer.totalDecayRate]

/-- 主结果实例（中文）：由 `demoBridge` 得到
`I0/I = 1 + (3/2)*4` 以及 `τ0/τ(4) = χ'_2(0)/χ'_{14}(0)`。

Instance of the primary result: `demoBridge` yields
`I0/I = 1 + (3/2)*4` and `τ0/τ(4) = χ'_2(0)/χ'_{14}(0)`. -/
theorem demo_Result :
    SternVolmer.sternVolmerRatio 2 3 4
        = 1 + SternVolmer.sternVolmerConstant 2 3 * 4
      ∧ SternVolmer.lifetimeRatio 2 3 4
        = staticDispersion 2 / staticDispersion 14 :=
  ⟨(Result 2 3 4 14 demoBridge).1, (Result 2 3 4 14 demoBridge).2.1⟩

/-- 寿命读数取值（中文）：`τ0/τ(4) = 7`。

Lifetime reading value: `τ0/τ(4) = 7`. -/
theorem demo_lifetime : SternVolmer.lifetimeRatio 2 3 4 = 7 := by
  norm_num [SternVolmer.lifetimeRatio, SternVolmer.intrinsicLifetime,
    SternVolmer.quenchedLifetime, SternVolmer.totalDecayRate]

/-- 色散比取值（中文）：`χ'_2(0)/χ'_{14}(0) = (1/2)/(1/14) = 7`，与寿命
读数一致。

Dispersion-ratio value: `χ'_2(0)/χ'_{14}(0) = (1/2)/(1/14) = 7`, matching the
lifetime reading. -/
theorem demo_dispersion_ratio :
    staticDispersion 2 / staticDispersion 14 = 7 := by
  rw [staticDispersion_eq_inv 2 (by norm_num),
    staticDispersion_eq_inv 14 (by norm_num)]
  norm_num

/-- 排除点（中文）：若把线宽错误地取为 `1` 而不是总衰变率 `14`，则色散比
为 `1/2`，不等于寿命读数 `7`。这说明线宽识别桥前提是实质条件，而不是
定义展开。

Exclusion point: with the linewidth wrongly set to `1` instead of the total
decay rate `14`, the dispersion ratio is `1/2`, not the lifetime reading `7`.
The linewidth-identification bridge is therefore a substantive hypothesis, not
a definitional identity. -/
theorem demo_bridge_needed :
    SternVolmer.lifetimeRatio 2 3 4
      ≠ staticDispersion 2 / staticDispersion 1 := by
  norm_num [SternVolmer.lifetimeRatio, SternVolmer.intrinsicLifetime,
    SternVolmer.quenchedLifetime, SternVolmer.totalDecayRate, staticDispersion,
    lorentzDispersion]

/-- 直接频率嵌入的反例（中文）：对 `k0 = 2`、`kq = 3`（`K_SV ≠ 0`），不存在
满足右端 `KKR.EvenDispersion` 且逐点等于 Stern–Volmer 直线的色散分量。

Counterexample to the direct frequency embedding: for `k0 = 2`, `kq = 3`
(`K_SV ≠ 0`) there is no dispersion part satisfying the right endpoint's
`KKR.EvenDispersion` and coinciding pointwise with the Stern–Volmer line. -/
theorem demo_no_direct_embedding :
    ¬ ∃ χ : KKR.Susceptibility,
        KKR.EvenDispersion χ ∧
          (∀ ω : ℝ, χ.chi_re ω = SternVolmer.sternVolmerRatio 2 3 ω) :=
  no_KKR_dispersion_of_nontrivial_SV 2 3 (by norm_num) (by norm_num)

end Examples

end

end ChemRelation
