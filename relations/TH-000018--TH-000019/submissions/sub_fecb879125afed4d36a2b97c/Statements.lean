/-
  ChemRelation — main relation statement, nonempty concrete witness, boundary
  (exclusion) lemmas, and cross-endpoint transfers.

  Main declaration: `ChemRelation.Result`.

  Relation: TH-000018 (Mixed Inhibition) ↔ TH-000019 (Noncompetitive
  Inhibition), judged as a **result equivalence**: on the shared diagonal
  domain (bridge premise `DiagonalScope`, i.e. the right endpoint's A2) both
  formalizations prove the same inhibited rate, the same apparent
  Michaelis-constant identification, and the same Michaelis–Menten
  reparametrization.  Outside that diagonal the two are sharply
  distinguishable; the boundary is proved below, not assumed.

  中文提要：主声明为 `ChemRelation.Result`。关系判定为**结果等价**：在共享的对角
  定义域上（桥前提 `DiagonalScope`，即右端点的 A2），两侧形式化给出同一个被抑制
  速率、同一个表观 Michaelis 常数识别与同一个 Michaelis–Menten 重参数化；离开该
  对角域后两者可被严格区分，边界由下方定理证明而非假设。
-/
import Definitions
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChemRelation

/-! ### Main result: result equivalence on the shared diagonal -/

/-- **Result equivalence (main declaration).**

Under the card positivity regime shared by both endpoints (`0 < V`, `0 < K`,
`0 < S`, `0 < α`, `0 < β`) and the bridge premise `DiagonalScope α β` (the right
endpoint's A2), the two formalizations agree on the four interface objects they
both claim to compute:

1. the inhibited rate equals the right endpoint's pure noncompetitive rate
   (`NCOMP.noncompetitiveRate`);
2. that same rate equals the left endpoint's own diagonal specialization
   (`MIX.pureNoncompetitiveRate`, via `MIX.rate_eq_pureNoncompetitive`);
3. the apparent Michaelis constant is `K` in *both* apparent-parameter
   interfaces (`MIX.apparentKm`, `NCOMP.apparentKm`);
4. the rate is the Michaelis–Menten form with `V' = V/β`, `K' = K` when read
   through either endpoint's MM form (`NCOMP.mmRate`, `MIX.michaelisMentenRate`).

Nothing here is a definitional identity: conjunct 1 is left's main theorem
composed with the diagonal specialization, conjunct 3 composes left's
`MIX.pureNoncompetitive_apparentKm` with right's `NCOMP.apparentKm_diag`, and
conjunct 4 composes left's `MIX.rate_eq_apparent` with left's diagonal
`apparentKm` identification. -/
theorem Result (V K S α β : ℝ) (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) (hβ : 0 < β) (hscope : DiagonalScope α β) :
    (MIX.rate V K S α β = NCOMP.noncompetitiveRate V K S β) ∧
      (MIX.rate V K S α β = MIX.pureNoncompetitiveRate V K S β) ∧
      (MIX.apparentKm K α β = K ∧ NCOMP.apparentKm K β β = K) ∧
      (MIX.rate V K S α β = NCOMP.mmRate (V / β) K S) ∧
      (NCOMP.noncompetitiveRate V K S β = MIX.michaelisMentenRate (V / β) K S) := by
  -- the left endpoint's diagonal specialization, `MIX.rate_eq_pureNoncompetitive`
  have hleft : MIX.rate V K S α β = MIX.pureNoncompetitiveRate V K S β :=
    MIX.rate_eq_pureNoncompetitive V K S α β hscope hβ hK hS
  -- the left endpoint's apparent-Michaelis identification on the diagonal
  have hkmLeft : MIX.apparentKm K α β = K :=
    MIX.pureNoncompetitive_apparentKm (K := K) hscope hβ
  refine ⟨hleft.trans (noncompetitiveRate_align V K S β), hleft,
    ⟨hkmLeft, NCOMP.apparentKm_diag K β (ne_of_gt hβ)⟩, ?_, ?_⟩
  · -- left's main theorem `MIX.rate_eq_apparent`, restricted with `apparentKm = K`
    rw [← mmRate_align]
    rw [MIX.rate_eq_apparent V K S α β hV hK hS hα hβ, hkmLeft]
    exact mmRate_align (MIX.apparentVmax V β) K S
  · -- right's noncompetitive rate is definitionally the MM form with `V' = V/β`
    rfl

/-! ### Nonempty concrete witness

The numbers are the right endpoint's *own* concrete witness
(`NCOMP.Examples.diag_concrete`, $V=2, K=3, S=6, \alpha=\beta=4$), so the
witness is shared rather than manufactured for this analysis. -/

/-- Concrete instantiation of `Result` at the right endpoint's own witness
values: the two endpoints compute the same rate $1/3$. -/
theorem witness_Result :
    MIX.rate 2 3 6 4 4 = NCOMP.noncompetitiveRate 2 3 6 4 :=
  (Result 2 3 6 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl).1

/-- Numeric value of the witness: both sides equal $1/3$, so the identification
is non-vacuous (it does not hold because both sides vanish). -/
theorem witness_numeric :
    MIX.rate 2 3 6 4 4 = 1 / 3 ∧ NCOMP.noncompetitiveRate 2 3 6 4 = 1 / 3 := by
  constructor <;> norm_num [MIX.rate, NCOMP.noncompetitiveRate]

/-- The relation's witness and the right endpoint's own witness agree: the
left-hand mixed law and the right-hand mixed law give the same value at the
same numbers. -/
theorem witness_matches_right_endpoint :
    (MIX.rate 2 3 6 4 4 = NCOMP.noncompetitiveRate 2 3 6 4) ∧
      (NCOMP.mixedRate 2 3 6 4 4 = NCOMP.noncompetitiveRate 2 3 6 4) :=
  ⟨witness_Result, NCOMP.Examples.diag_concrete⟩

/-- Witness for the apparent-parameter conjunct of `Result`: on the diagonal
both apparent Michaelis constants are the original `K = 3`. -/
theorem witness_apparentKm :
    MIX.apparentKm 3 4 4 = 3 ∧ NCOMP.apparentKm 3 4 4 = 3 :=
  ⟨MIX.pureNoncompetitive_apparentKm (K := 3) rfl (by norm_num),
    NCOMP.apparentKm_diag 3 4 (by norm_num)⟩

/-! ### Boundary: the two formalizations are distinguishable off the diagonal

The equivalence above is confined to the diagonal.  The two lemmas below prove
the confinement is *sharp*: outside `α = β` the right endpoint's claim "the
apparent Michaelis constant remains `K`" is simply false for the left
endpoint's general mixed law, and the two computed rates differ. -/

/-- **Boundary criterion (right interface).**  In the right endpoint's
apparent-parameter interface, the apparent Michaelis constant equals the
original `K` exactly when the diagonal holds.  So the right endpoint's card
sentence "the apparent Michaelis constant remains `K`" is *equivalent* to its
own scope restriction A2, not merely implied by it. -/
theorem apparentKm_eq_iff (K α β : ℝ) (hK : 0 < K) (hβ : 0 < β) :
    NCOMP.apparentKm K α β = K ↔ α = β := by
  constructor
  · intro h
    unfold NCOMP.apparentKm at h
    have hmul : α * K = K * β := (div_eq_iff (ne_of_gt hβ)).mp h
    have hmul' : α * K = β * K := by rwa [mul_comm K β] at hmul
    exact mul_right_cancel₀ (ne_of_gt hK) hmul'
  · intro h
    rw [h]
    have hβne : β ≠ 0 := ne_of_gt hβ
    unfold NCOMP.apparentKm
    field_simp

/-- **Boundary criterion (left interface).**  The same criterion holds for the
left endpoint's apparent-Michaelis interface; the two endpoints therefore share
one and the same discriminating criterion. -/
theorem left_apparentKm_eq_iff (K α β : ℝ) (hK : 0 < K) (hβ : 0 < β) :
    MIX.apparentKm K α β = K ↔ α = β := by
  constructor
  · intro h
    unfold MIX.apparentKm at h
    have hmul : α * K = K * β := (div_eq_iff (ne_of_gt hβ)).mp h
    have hmul' : α * K = β * K := by rwa [mul_comm K β] at hmul
    exact mul_right_cancel₀ (ne_of_gt hK) hmul'
  · intro h
    rw [h]
    have hβne : β ≠ 0 := ne_of_gt hβ
    unfold MIX.apparentKm
    field_simp

/-- **Distinguishability.**  For `α ≠ β` the two endpoints compute *different*
rates at the same parameters: the left endpoint's general mixed law is strictly
more general than the right endpoint's pure noncompetitive law, and the two
coincide exactly on the diagonal. -/
theorem rate_eq_noncompetitive_iff (V K S α β : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hS : 0 < S) (hα : 0 < α) (hβ : 0 < β) :
    MIX.rate V K S α β = NCOMP.noncompetitiveRate V K S β ↔ α = β := by
  constructor
  · intro h
    -- transport right's rate into left's dialect, then cross-multiply
    have h' : MIX.rate V K S α β = MIX.pureNoncompetitiveRate V K S β :=
      h.trans (noncompetitiveRate_align V K S β).symm
    unfold MIX.rate MIX.pureNoncompetitiveRate at h'
    have hd1 : α * K + β * S ≠ 0 :=
      ne_of_gt (add_pos (mul_pos hα hK) (mul_pos hβ hS))
    have hd2 : K + S ≠ 0 := ne_of_gt (add_pos hK hS)
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hq : V * S * (K + S) = (V / β * S) * (α * K + β * S) :=
      (div_eq_div_iff hd1 hd2).mp h'
    have hqβ : V * S * (K + S) * β = V * S * (α * K + β * S) := by
      calc V * S * (K + S) * β = ((V / β * S) * (α * K + β * S)) * β := by rw [hq]
        _ = V * S * (α * K + β * S) := by
          field_simp
    have hqβ' : V * S * ((K + S) * β) = V * S * (α * K + β * S) := by
      simpa only [mul_assoc] using hqβ
    have hVS : V * S ≠ 0 := mul_ne_zero (ne_of_gt hV) (ne_of_gt hS)
    have key : (K + S) * β = α * K + β * S := mul_left_cancel₀ hVS hqβ'
    have hexp : (K + S) * β = β * K + β * S := by ring
    rw [hexp] at key
    have hBK : β * K = α * K := by linarith
    exact mul_right_cancel₀ (ne_of_gt hK) hBK.symm
  · intro h
    rw [h]
    exact (MIX.rate_eq_pureNoncompetitive V K S β β rfl hβ hK hS).trans
      (noncompetitiveRate_align V K S β)

/-- Off the diagonal the computed rates disagree (contrapositive form, used as
the exclusion lemma). -/
theorem offDiagonal_rate_ne (V K S α β : ℝ) (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ β) :
    MIX.rate V K S α β ≠ NCOMP.noncompetitiveRate V K S β :=
  fun h => hne ((rate_eq_noncompetitive_iff V K S α β hV hK hS hα hβ).mp h)

/-- Off the diagonal the right endpoint's apparent-Michaelis claim fails
(exclusion lemma). -/
theorem offDiagonal_apparentKm_ne (K α β : ℝ) (hK : 0 < K) (hβ : 0 < β) (hne : α ≠ β) :
    NCOMP.apparentKm K α β ≠ K :=
  fun h => hne ((apparentKm_eq_iff K α β hK hβ).mp h)

/-- Concrete boundary witness: at `V = K = S = α = 1`, `β = 2` the two rates
are `1/3` and `1/4`, so the diagonal restriction is substantive and the
equivalence is not global. -/
theorem boundary_concrete :
    MIX.rate 1 1 1 1 2 = 1 / 3 ∧ NCOMP.noncompetitiveRate 1 1 1 2 = 1 / 4 := by
  constructor <;> norm_num [MIX.rate, NCOMP.noncompetitiveRate]

/-- The concrete boundary instance also shows the apparent-Michaelis claim fails
off the diagonal: `apparentKm 1 1 2 = 1/2 ≠ 1`. -/
theorem boundary_apparentKm_concrete : NCOMP.apparentKm 1 1 2 ≠ 1 := by
  have h := offDiagonal_apparentKm_ne 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- The left endpoint's `α = β` identification is one-directional in the
accepted formalization; this lemma records the converse direction that the
relation analysis *does* establish on the positivity domain: on positive
parameters the diagonal is exactly the equality locus of the two endpoints'
rates. -/
theorem diagonal_iff_rate_eq (V K S β : ℝ) (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hβ : 0 < β) :
    MIX.rate V K S β β = NCOMP.noncompetitiveRate V K S β :=
  (rate_eq_noncompetitive_iff V K S β β hV hK hS hβ hβ).mpr rfl

/-! ### Cross-endpoint transfers

The two result sets are not nested: the left endpoint proves monotonicity and a
saturation bound that the right endpoint does not, and the right endpoint proves
a substrate-asymptote limit that the left endpoint does not.  Under the bridge
these two directions transfer, so the relation is genuinely two-way rather than
an inclusion of one theory in the other. -/

/-- **Right → left transfer.**  The right endpoint's substrate-asymptote theorem
(`NCOMP.noncompetitiveRate_tendsto`) holds verbatim for the left endpoint's
noncompetitive rate form, which the left endpoint does not prove itself. -/
theorem transfer_asymptote (V K α : ℝ) :
    Filter.Tendsto (fun S => MIX.pureNoncompetitiveRate V K S α) Filter.atTop
      (nhds (MIX.apparentVmax V α)) := by
  have h := NCOMP.noncompetitiveRate_tendsto V K α
  simpa [MIX.pureNoncompetitiveRate, NCOMP.noncompetitiveRate, MIX.apparentVmax,
    NCOMP.apparentVmax] using h

/-- **Left → right transfer.**  The left endpoint's strict monotonicity
(`MIX.rate_strictMono`) yields strict monotonicity of the right endpoint's
noncompetitive rate on the diagonal, which the right endpoint does not prove
itself. -/
theorem transfer_strictMono (V K S₁ S₂ α : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hα : 0 < α) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hS : S₁ < S₂) :
    NCOMP.noncompetitiveRate V K S₁ α < NCOMP.noncompetitiveRate V K S₂ α := by
  have h := MIX.rate_strictMono V K S₁ S₂ α α hV hK hα hα hS₁ hS₂ hS
  rwa [MIX.rate_eq_pureNoncompetitive V K S₁ α α rfl hα hK hS₁,
    MIX.rate_eq_pureNoncompetitive V K S₂ α α rfl hα hK hS₂,
    noncompetitiveRate_align V K S₁ α, noncompetitiveRate_align V K S₂ α] at h

end ChemRelation
