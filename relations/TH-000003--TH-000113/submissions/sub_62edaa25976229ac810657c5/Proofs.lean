/-
  Proofs.lean — 证明层 / proof layer
  TH-000003 (Eyring) ⟷ TH-000113 (STAB)

  主结论（供 `Theory.lean` 的 `ChemRelation.Result` 引用）：
    `response_identification`      — 两侧由同一 `k_B T` 标度生成；
    `state_gibbs_eq`               — 桥 B2 的代数内容；
    `response_identity`            — 可观测量恒等式：`k_ideal` 的活化因子是状态的指数项；
    `kappa_confusion_counterexample` — 可区分性：同名 `κ_T` 与透射系数不可等同；
    `witness_left` / `witness_right` / `witness_bridge` / `witness_identity` — 非空具体见证。
-/
import Statements
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace ChemRelation

open ChemLean.Kernel Filter
open ChemLean.Theory.Eyring
open scoped Topology

noncomputable section

@[simp] theorem witnessF_apply (t v : ℝ) :
    witnessF t v = (v*v - t*t)/2 + t*v - 3*v - t - 2 := rfl

/-- 辅助：`s ↦ s*s` 在 `t` 处导数为 `2t`。 -/
theorem hasDerivAt_sq (t : ℝ) : HasDerivAt (fun s : ℝ => s * s) (2 * t) t := by
  have h := (hasDerivAt_id t).mul (hasDerivAt_id (x := t))
  convert h using 1 <;> (try (ext s <;> rfl)) <;> simp [id] <;> ring_nf

/-- `F t v` 对 `t` 的偏导为 `−t + v − 1`。 / `∂_t F t v = -t + v - 1`. -/
theorem deriv_witnessF_t (v t : ℝ) : deriv (fun s => witnessF s v) t = -t + v - 1 := by
  have h3 : HasDerivAt (fun s : ℝ => witnessF s v) (-t + v - 1) t := by
    have hs := hasDerivAt_sq t
    have h1 := (hs.const_mul (-(1/2))).add_const (v*v/2)
    have h2 := (h1.add ((hasDerivAt_id t).const_mul v))
    have h3' := (h2.sub (hasDerivAt_id t)).add_const (-(3*v) - 2)
    convert h3' using 1
    · ext s; simp [witnessF]; ring
    · ring
  exact h3.deriv

/-- `F t v` 对 `v` 的偏导为 `v − 3 + t`。 / `∂_v F t v = v - 3 + t`. -/
theorem deriv_witnessF_v (t v : ℝ) : deriv (fun s => witnessF t s) v = v - 3 + t := by
  have h3 : HasDerivAt (fun s : ℝ => witnessF t s) (v - 3 + t) v := by
    have hs := hasDerivAt_sq v
    have h1 := (hs.const_mul (1/2)).add_const (-(t*t/2))
    have h2 := (h1.add ((hasDerivAt_id v).const_mul t))
    have h3' := (h2.sub ((hasDerivAt_id v).const_mul 3)).add_const (-t - 2)
    convert h3' using 1
    · ext s; simp [witnessF]; ring_nf
    · ring
  exact h3.deriv

/-! ## P1 响应识别 / Response identification -/

/-- 两侧共享同一 `k_B T`。 / Both sides are driven by the same `k_B T` on the shared state. -/
theorem response_identification (c : Candidate) : ResponseIdentification c := by
  refine ⟨c.state_matches, rfl, ?_⟩
  rw [map_T, map_kB, c.state_matches]

/-! ## P2 桥 B2 的代数内容 / Algebraic content of B2 -/

/-- 桥 B2 的第二分量。 / Under B2 the activation slot equals the state Gibbs value. -/
theorem state_gibbs_eq (c : Candidate) (F : ℝ → ℝ → ℝ)
    (hB2 : bridge_deltaG_from_state c F) :
    c.model.deltaG = map_deltaG_to_state c F :=
  hB2.2

/-! ## P3 可观测量恒等式 / Observable identity -/

/-- 由左方 `idealRate` 的闭式与 B2 的代数内容直接得到。
    Follows directly from the left closed form and the algebraic content of B2. -/
theorem response_identity (c : Candidate) (F : ℝ → ℝ → ℝ) :
    ResponseIdentity_statement c F := by
  intro hB2
  rw [EyringModel.idealRate, EyringModel.frequencyFactor, EyringModel.exponentialFactor,
    c.state_matches, hB2.2]

/-! ## 见证的数值事实 / Numeric facts for the witness -/

/-- 见证候选上 `cv = 1`。 / `cv = 1` on the witness. -/
theorem witness_cv : STAB.cv witness.state witness.entropy = 1 := by
  show (1:ℝ) * deriv (fun t => t - 1 + 1) 1 = 1
  have h : HasDerivAt (fun t : ℝ => t - 1 + 1) 1 1 := ((hasDerivAt_id (x := (1:ℝ))).sub_const 1).add_const 1
  rw [h.deriv]; norm_num

/-- 见证候选上 `κ_T = 1`。 / `kappa = 1` on the witness. -/
theorem witness_kappa : STAB.kappa witness.state witnessVol = 1 := by
  have h : HasDerivAt (fun p : ℝ => (3:ℝ) - 1 - p) (-1) 1 := by
    have h1 : HasDerivAt (fun _ : ℝ => (2:ℝ)) 0 1 := hasDerivAt_const (x := (1:ℝ)) (c := (2:ℝ))
    have h2 : HasDerivAt (fun p : ℝ => (1:ℝ) * p) (1 * 1) 1 :=
      HasDerivAt.const_mul (1:ℝ) (hasDerivAt_id (x := (1:ℝ)))
    have h3 := h1.sub h2
    convert h3 using 1
    · ext p; simp only [Pi.sub_apply]; ring
    · norm_num
  have hk : STAB.kappa witness.state witnessVol
      = -deriv (fun p : ℝ => (3:ℝ) - 1 - p) 1 / 1 := rfl
  rw [hk]
  have hval : deriv (fun p : ℝ => (3:ℝ) - 1 - p) 1 = -1 := h.deriv
  rw [hval]
  norm_num

/-- 见证候选上 `α = -1`。 / `alpha = -1` on the witness. -/
theorem witness_alpha : STAB.alpha witness.state witnessVol = -1 := by
  have h : HasDerivAt (fun t : ℝ => (3:ℝ) - t - 1) (-1) 1 := by
    have h1 : HasDerivAt (fun _ : ℝ => (2:ℝ)) 0 1 := hasDerivAt_const (x := (1:ℝ)) (c := (2:ℝ))
    have h2 : HasDerivAt (fun t : ℝ => (1:ℝ) * t) (1 * 1) 1 :=
      HasDerivAt.const_mul (1:ℝ) (hasDerivAt_id (x := (1:ℝ)))
    have h3 := h1.sub h2
    convert h3 using 1
    · ext t; simp only [Pi.sub_apply]; ring
    · norm_num
  have ha : STAB.alpha witness.state witnessVol
      = deriv (fun t : ℝ => (3:ℝ) - t - 1) 1 / 1 := rfl
  rw [ha]
  have hval : deriv (fun t : ℝ => (3:ℝ) - t - 1) 1 = -1 := h.deriv
  rw [hval]
  norm_num

/-- 见证 Eyring 模型：`k_ideal = exp 4`、`k = 2 exp 4`、且严格正。
    Witness Eyring model: `k_ideal = exp 4`, `k = 2 exp 4`, strictly positive. -/
theorem witness_left :
    witness.model.idealRate = Real.exp 4 ∧ witness.model.rate = 2 * Real.exp 4
      ∧ 0 < witness.model.rate := by
  have hI : witness.model.idealRate = Real.exp 4 := by
    rw [EyringModel.idealRate, EyringModel.frequencyFactor, EyringModel.exponentialFactor]
    simp [witness, witnessModel]
  have hR : witness.model.rate = 2 * Real.exp 4 := by
    rw [EyringModel.rate, EyringModel.frequencyFactor, EyringModel.exponentialFactor]
    simp [witness, witnessModel]
  refine ⟨hI, hR, ?_⟩
  rw [hR]
  apply mul_pos (by norm_num) (Real.exp_pos _)

/-- 见证侧：右方 `STAB.stable_responses` 的全部前提在见证数据上可满足，且给出具体数值。
    The right theorem's premises are satisfiable on the witness data, with concrete values. -/
theorem witness_right :
    STAB.cv witness.state witness.entropy = 1 ∧ STAB.kappa witness.state witnessVol = 1
      ∧ STAB.alpha witness.state witnessVol = -1 ∧ witness.model.kappa = 2 := by
  refine ⟨witness_cv, witness_kappa, witness_alpha, rfl⟩

/-- 见证桥 B2：`ΔG‡ = F(T,V) + TV` 且 `S = -∂_t F`。
    Bridge B2 holds on the witness. -/
theorem witness_bridge : bridge_deltaG_from_state witness witnessF := by
  refine ⟨?_, ?_⟩
  · filter_upwards with t
    rw [deriv_witnessF_t]
    show -(-t + 1 - 1) = t - 1 + 1
    ring
  · show (-4:ℝ) = witnessF 1 1 + 1 * 1
    rw [witnessF_apply]; norm_num

/-! ## P4 可区分性 / Distinguishability boundary -/

/-- 同名 `κ` 不是结果等价：见证上 `κ_T = 1` 而透射系数 `κ = 2`。
    Same-glyph `κ` is not a result equivalence: `κ_T = 1` but `κ = 2` on the witness. -/
theorem kappa_confusion_counterexample :
    STAB.kappa witness.state witnessVol ≠ witness.model.kappa := by
  rw [witness_kappa]
  show (1:ℝ) ≠ 2
  norm_num

/-! ## P6 见证点上的 P3 数值实例 / Numeric P3 instance on the witness -/

/-- 见证点上 P3 的数值实例。 / Numeric instance of P3 on the witness. -/
theorem witness_identity :
    ResponseIdentity_statement witness witnessF :=
  response_identity witness witnessF

end

end ChemRelation
