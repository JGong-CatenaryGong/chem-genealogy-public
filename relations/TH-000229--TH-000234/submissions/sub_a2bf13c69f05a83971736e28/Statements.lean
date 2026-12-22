import Proofs
import Definitions
import Mathlib.Tactic

/-!
# Main relation statements, boundary lemmas, and concrete witnesses

Primary declaration: `ChemRelation.Result` (`conditionalComposition` between
TH-000229 `NO` and TH-000234 `RIMCONF`).

Also proved here:
* `ChemRelation.tailRegime_composition` — monotone trend in truncation rank `k`;
* `ChemRelation.sameBarrierRate_differentTailWeight` — quantitative non-equivalence
  (identical barriers and rates can accompany different discarded weights);
* `ChemRelation.bridgeFailure_decouples` — failure of the domain–funnel bridge
  `BP1` decouples barrier/rate zero from discarded weight and truncation error;
* `ChemRelation.Witness.witness_Result` and `witness_Result_exact` — non-empty
  concrete instances of `ResultStatement` in the lossy and exact regimes.
-/

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-- **Primary relation theorem (`ChemRelation.Result`, conditional composition).**

    Let `M` be a hard-confinement model on `Q = Fin n`, let `c` be an ordered
    principal-expansion weight vector (`NO.OrderedWeights c`), `k` a truncation
    rank, and `A > 0`, `kB > 0`, `T > 0` shared rate parameters.  Assume the
    explicit domain–funnel bridge `bridgePremise M c k` (`M.Dagg = tailDomain k`
    and `M.C = coeffSupport c`).  Then:

    * the funnel support `coeffSupport c` is exactly the set of indices with
      strictly positive natural occupation `0 < NO.natOcc c i`;
    * empty overlap `M.Dagg ∩ M.C = ∅` is equivalent to vanishing discarded weight
      `NO.tailWeightSq k c = 0`, exact operator recovery `NO.truncOp k c = NO.diagOp c`,
      zero Hilbert–Schmidt truncation error, infinite barrier
      `RIMCONF.domainBarrier M M.Dagg = ⊤`, and zero rate
      `RIMCONF.domainRate M A kB T M.Dagg = 0`;
    * in that exact regime, `NO.truncOp k c` is an exact rank-`k` approximant
      (`NO.RankLe (NO.diagOp c) k`) and no continuous path in `M.Dagg` reaches `M.C`;
    * in the lossy regime `(M.Dagg ∩ M.C).Nonempty`, the discarded weight and
      truncation error are strictly positive, EVERY rank-`k` approximation `X`
      (via `NO.optimal_unnormalized`) has strictly positive Hilbert–Schmidt error
      and `X ≠ NO.diagOp c` (so `¬ NO.RankLe (NO.diagOp c) k`), while the barrier
      is finite (`≠ ⊤`), bounded below by `0`, with strictly positive Arrhenius rate,
      and Right's domain-inclusion barrier/rate monotonicities hold.

    This is a conditional composition of the zero/nonzero dichotomy, not a model
    or result equivalence between `tailWeightSq` and `B(D)` or `k(D)` (see
    `sameBarrierRate_differentTailWeight` and `bridgeFailure_decouples`). -/
theorem Result {n : ℕ} (M : RIMCONF.ConfinementModel (Fin n))
    (c : Fin n → ℝ) (k : ℕ) {A kB T : ℝ}
    (hc : NO.OrderedWeights c) (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T)
    (hbridge : bridgePremise M c k) :
    ResultStatement M c k A kB T :=
  result M c k hc hA hkB hT hbridge

/-- Monotone rank-index composition: for `k₁ ≤ k₂`, discarded weight decreases,
    residual-tail funnel barrier increases, and residual-tail rate decreases. -/
theorem tailRegime_composition {n : ℕ} (F : Fin n → ℝ) (FR : ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (c : Fin n → ℝ)
    (hF : ∀ q, FR ≤ F q) {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    NO.tailWeightSq k₂ c ≤ NO.tailWeightSq k₁ c ∧
    RIMCONF.barrier F FR (tailDomain k₁) (coeffSupport c) ≤
      RIMCONF.barrier F FR (tailDomain k₂) (coeffSupport c) ∧
    RIMCONF.rateConstant A kB T
        (RIMCONF.barrier F FR (tailDomain k₂) (coeffSupport c)) ≤
      RIMCONF.rateConstant A kB T
        (RIMCONF.barrier F FR (tailDomain k₁) (coeffSupport c)) :=
  tailRegime_antitone_barrier_rate F FR hk c hF hA hkB hT

namespace Witness

/-- Two-level free energy on `Fin 2`: `0 ↦ 0`, nonzero (`1`) `↦ 2`. -/
def witnessF : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else 2

/-- Hard-confinement model on `Fin 2` with `Dsol = univ`, `Dagg = tailDomain k`,
    `C = coeffSupport NO.witnessC`, `F = witnessF`, `FR = 0`. -/
def witnessModel (k : ℕ) : RIMCONF.ConfinementModel (Fin 2) where
  coordinate := RIMCONF.MotionCoordinate.torsional
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := tailDomain k
  C := coeffSupport NO.witnessC
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    dsimp [witnessF]
    split_ifs <;> norm_num

/-- The concrete model satisfies bridge premise `BP1` for every `k`. -/
lemma witnessModel_bridge (k : ℕ) :
    bridgePremise (witnessModel k) NO.witnessC k := ⟨rfl, rfl⟩

/-- `NO.witnessC = (4/5, 3/5)` has nonincreasing squared weights. -/
lemma witnessC_ordered : NO.OrderedWeights NO.witnessC := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [NO.witnessC] at hij ⊢
  norm_num

/-- At `k = 0` the discarded tail weight is the full squared norm `1`. -/
lemma witnessC_tail0 : NO.tailWeightSq 0 NO.witnessC = 1 := by
  unfold NO.tailWeightSq
  simp [NO.witnessC, Fin.sum_univ_two]
  norm_num

/-- At `k = 1` the discarded tail weight is `9/25`. -/
lemma witnessC_tail1 : NO.tailWeightSq 1 NO.witnessC = 9 / 25 := by
  unfold NO.tailWeightSq
  simp [NO.witnessC, Fin.sum_univ_two]
  norm_num

/-- At `k = 2` all indices lie in the retained prefix, so the tail weight is `0`. -/
lemma witnessC_tail2 : NO.tailWeightSq 2 NO.witnessC = 0 := by
  have hall : ∀ i : Fin 2, (i : ℕ) < 2 := fun i => i.2
  unfold NO.tailWeightSq
  simp [hall]

/-- For `k = 1`, the overlap `tailDomain 1 ∩ coeffSupport witnessC` is the
    singleton `{(1 : Fin 2)}`, where `witnessF = 2`, so the barrier is `(2 : WithTop ℝ)`. -/
lemma witnessModel1_barrier :
    RIMCONF.domainBarrier (witnessModel 1) (witnessModel 1).Dagg =
      ((2 : ℝ) : WithTop ℝ) := by
  have hne : (tailDomain 1 ∩ coeffSupport NO.witnessC).Nonempty := by
    refine ⟨(1 : Fin 2), ?_⟩
    simp [tailDomain, coeffSupport, NO.witnessC]
  have h := barrier_eq_const_of_mem_eq witnessF 0 2 hne (by
    intro q hq
    fin_cases q <;> simp [tailDomain, coeffSupport, NO.witnessC, witnessF] at hq ⊢)
  exact h

/-- At `k = 1` and `A = kB = T = 1`, the aggregate-domain funnel rate is `exp(-2)`. -/
lemma witnessModel1_rate :
    RIMCONF.domainRate (witnessModel 1) 1 1 1 (witnessModel 1).Dagg =
      Real.exp (-2) := by
  unfold RIMCONF.domainRate
  rw [witnessModel1_barrier, RIMCONF.rateConstant_coe]
  norm_num

/-- Flat free energy `F ≡ 0` (`FR = 0`) with `Dagg = tailDomain k` and
    `C = coeffSupport witnessC`, used to separate quantitative values. -/
def flatModel (k : ℕ) : RIMCONF.ConfinementModel (Fin 2) where
  coordinate := RIMCONF.MotionCoordinate.vibrational
  F := fun _ => 0
  FR := 0
  Dsol := Set.univ
  Dagg := tailDomain k
  C := coeffSupport NO.witnessC
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by intro q _; exact le_rfl

lemma flatModel_barrier_zero {k : ℕ} (hne : (tailDomain k ∩ coeffSupport NO.witnessC).Nonempty) :
    RIMCONF.domainBarrier (flatModel k) (flatModel k).Dagg = ((0 : ℝ) : WithTop ℝ) := by
  have h := barrier_eq_const_of_mem_eq (fun _ => 0) 0 0 hne (by intro q _; simp)
  exact h

lemma flatModel_rate_one {k : ℕ}
    (hbar : RIMCONF.domainBarrier (flatModel k) (flatModel k).Dagg =
      ((0 : ℝ) : WithTop ℝ)) :
    RIMCONF.domainRate (flatModel k) 1 1 1 (flatModel k).Dagg = 1 := by
  unfold RIMCONF.domainRate
  rw [hbar, RIMCONF.rateConstant_coe]
  norm_num

lemma flatModel0_barrier :
    RIMCONF.domainBarrier (flatModel 0) (flatModel 0).Dagg = ((0 : ℝ) : WithTop ℝ) :=
  flatModel_barrier_zero (by
    refine ⟨(0 : Fin 2), ?_⟩
    simp [tailDomain, coeffSupport, NO.witnessC])

lemma flatModel1_barrier :
    RIMCONF.domainBarrier (flatModel 1) (flatModel 1).Dagg = ((0 : ℝ) : WithTop ℝ) :=
  flatModel_barrier_zero (by
    refine ⟨(1 : Fin 2), ?_⟩
    simp [tailDomain, coeffSupport, NO.witnessC])

lemma flatModel0_rate :
    RIMCONF.domainRate (flatModel 0) 1 1 1 (flatModel 0).Dagg = 1 :=
  flatModel_rate_one flatModel0_barrier

lemma flatModel1_rate :
    RIMCONF.domainRate (flatModel 1) 1 1 1 (flatModel 1).Dagg = 1 :=
  flatModel_rate_one flatModel1_barrier

/-- Alternative hard-confinement model with `Dagg = tailDomain 1` (so its domain
    part matches `k = 1`) but an EMPTY funnel `C = ∅`, which violates `BP1`. -/
def emptyFunnelModel : RIMCONF.ConfinementModel (Fin 2) where
  coordinate := RIMCONF.MotionCoordinate.torsional
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := tailDomain 1
  C := ∅
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    dsimp [witnessF]
    split_ifs <;> norm_num

/-- Full `ResultStatement` at the lossy concrete instance `k = 1` on `witnessModel 1`. -/
theorem witness_Result :
    ResultStatement (witnessModel 1) NO.witnessC 1 1 1 1 :=
  Result (witnessModel 1) NO.witnessC 1 witnessC_ordered
    (by norm_num) (by norm_num) (by norm_num) (witnessModel_bridge 1)

/-- Full `ResultStatement` at the exact concrete instance `k = 2` on `witnessModel 2`. -/
theorem witness_Result_exact :
    ResultStatement (witnessModel 2) NO.witnessC 2 1 1 1 :=
  Result (witnessModel 2) NO.witnessC 2 witnessC_ordered
    (by norm_num) (by norm_num) (by norm_num) (witnessModel_bridge 2)

/-- Explicit concrete values extracted in the lossy witness (`k = 1`), including
    positive discarded weight `9/25` and finite barrier `2` with rate `exp(-2)`. -/
theorem witness_lossy_values :
    0 < NO.tailWeightSq 1 NO.witnessC ∧
    NO.tailWeightSq 1 NO.witnessC = 9 / 25 ∧
    NO.hsSq (NO.diagOp NO.witnessC - NO.truncOp 1 NO.witnessC) = 9 / 25 ∧
    NO.truncOp 1 NO.witnessC ≠ NO.diagOp NO.witnessC ∧
    RIMCONF.domainBarrier (witnessModel 1) (witnessModel 1).Dagg =
      ((2 : ℝ) : WithTop ℝ) ∧
    RIMCONF.domainRate (witnessModel 1) 1 1 1 (witnessModel 1).Dagg =
      Real.exp (-2) := by
  have h := witness_Result
  unfold ResultStatement at h
  obtain ⟨_, _, _, _, _, _, _, hlossy⟩ := h
  have hne1 : ((witnessModel 1).Dagg ∩ (witnessModel 1).C).Nonempty := by
    refine ⟨(1 : Fin 2), ?_⟩
    simp [witnessModel, tailDomain, coeffSupport, NO.witnessC]
  obtain ⟨htpos, _, htrne, _, _, _, _, _, _, _, _⟩ := hlossy hne1
  have herr : NO.hsSq (NO.diagOp NO.witnessC - NO.truncOp 1 NO.witnessC) = 9 / 25 := by
    rw [NO.trunc_error, witnessC_tail1]
  exact ⟨htpos, witnessC_tail1, herr, htrne,
    witnessModel1_barrier, witnessModel1_rate⟩

/-- Explicit concrete values in the exact witness (`k = 2`): vanishing tail
    weight, exact recovery, infinite barrier `⊤`, zero rate, and path obstruction. -/
theorem witness_exact_values :
    NO.tailWeightSq 2 NO.witnessC = 0 ∧
    NO.truncOp 2 NO.witnessC = NO.diagOp NO.witnessC ∧
    NO.RankLe (NO.diagOp NO.witnessC) 2 ∧
    RIMCONF.domainBarrier (witnessModel 2) (witnessModel 2).Dagg = ⊤ ∧
    RIMCONF.domainRate (witnessModel 2) 1 1 1 (witnessModel 2).Dagg = 0 ∧
    (¬ ∃ γ : ℝ → Fin 2, Continuous γ ∧
      (∀ t, γ t ∈ (witnessModel 2).Dagg) ∧ ∃ t, γ t ∈ (witnessModel 2).C) := by
  have h := witness_Result_exact
  unfold ResultStatement at h
  obtain ⟨_, _, _, _, _, _, hexact, _⟩ := h
  have hempty : (witnessModel 2).Dagg ∩ (witnessModel 2).C = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨i, hi⟩
    have hki : 2 ≤ (i : ℕ) := by
      simpa [witnessModel, tailDomain] using hi.1
    have hi2 := i.2
    omega
  obtain ⟨htrunc, herr0, hrank, hBtop, hrate0, hpath⟩ := hexact hempty
  exact ⟨witnessC_tail2, htrunc, hrank, hBtop, hrate0, hpath⟩

end Witness

/-- **Quantitative non-equivalence boundary.**  Two hard-confinement models on
    `Fin 2` with constant free energy `F ≡ 0` and `FR = 0` have identical barriers
    (`B = 0`) and identical Arrhenius rates (`k_rate = 1` at `A = kB = T = 1`),
    while Left's discarded tail weights are different (`1` vs `9/25`).
    Consequently `NO.tailWeightSq` is not determined by `RIMCONF.domainBarrier`
    or `RIMCONF.domainRate`, so the proved relation is not `resultEquivalence`
    or `modelEquivalence`. -/
theorem sameBarrierRate_differentTailWeight :
    RIMCONF.domainBarrier (Witness.flatModel 0) (Witness.flatModel 0).Dagg =
      ((0 : ℝ) : WithTop ℝ) ∧
    RIMCONF.domainBarrier (Witness.flatModel 1) (Witness.flatModel 1).Dagg =
      ((0 : ℝ) : WithTop ℝ) ∧
    RIMCONF.domainRate (Witness.flatModel 0) 1 1 1 (Witness.flatModel 0).Dagg = 1 ∧
    RIMCONF.domainRate (Witness.flatModel 1) 1 1 1 (Witness.flatModel 1).Dagg = 1 ∧
    NO.tailWeightSq 0 NO.witnessC = 1 ∧
    NO.tailWeightSq 1 NO.witnessC = 9 / 25 ∧
    NO.tailWeightSq 0 NO.witnessC ≠ NO.tailWeightSq 1 NO.witnessC := by
  refine ⟨Witness.flatModel0_barrier, Witness.flatModel1_barrier,
    Witness.flatModel0_rate, Witness.flatModel1_rate,
    Witness.witnessC_tail0, Witness.witnessC_tail1, ?_⟩
  rw [Witness.witnessC_tail0, Witness.witnessC_tail1]
  norm_num

/-- **Bridge-failure / exclusion boundary (`BP1` is non-redundant).**  Even when
    `M.Dagg = tailDomain 1` matches Left's discarded domain, choosing a different
    funnel `M.C = ∅ ≠ coeffSupport NO.witnessC` makes `bridgePremise` false, and
    Right's barrier/rate sit at `(⊤, 0)` with path obstruction while Left's
    discarded weight and squared Hilbert–Schmidt truncation error equal `9/25 > 0`
    and the truncation operator differs from `NO.diagOp`.  Thus removing `BP1`
    decouples the two zero/nonzero regimes. -/
theorem bridgeFailure_decouples :
    ¬ bridgePremise Witness.emptyFunnelModel NO.witnessC 1 ∧
    RIMCONF.domainBarrier Witness.emptyFunnelModel
        Witness.emptyFunnelModel.Dagg = ⊤ ∧
    RIMCONF.domainRate Witness.emptyFunnelModel 1 1 1
        Witness.emptyFunnelModel.Dagg = 0 ∧
    NO.tailWeightSq 1 NO.witnessC = 9 / 25 ∧
    NO.hsSq (NO.diagOp NO.witnessC - NO.truncOp 1 NO.witnessC) = 9 / 25 ∧
    NO.truncOp 1 NO.witnessC ≠ NO.diagOp NO.witnessC := by
  have hnotbridge : ¬ bridgePremise Witness.emptyFunnelModel NO.witnessC 1 := by
    intro hb
    have hC : (∅ : Set (Fin 2)) = coeffSupport NO.witnessC := hb.2
    have h0 : (0 : Fin 2) ∈ coeffSupport NO.witnessC := by
      simp [coeffSupport, NO.witnessC]
    rw [← hC] at h0
    simp at h0
  have hempty : Witness.emptyFunnelModel.Dagg ∩ Witness.emptyFunnelModel.C = ∅ := by
    simp [Witness.emptyFunnelModel]
  have hbar : RIMCONF.domainBarrier Witness.emptyFunnelModel
      Witness.emptyFunnelModel.Dagg = ⊤ := by
    unfold RIMCONF.domainBarrier
    exact RIMCONF.barrier_eq_top_of_empty _ _ hempty
  have hrate : RIMCONF.domainRate Witness.emptyFunnelModel 1 1 1
      Witness.emptyFunnelModel.Dagg = 0 := by
    unfold RIMCONF.domainRate
    rw [hbar]
    exact RIMCONF.rateConstant_top 1 1 1
  have herr : NO.hsSq (NO.diagOp NO.witnessC - NO.truncOp 1 NO.witnessC) = 9 / 25 := by
    rw [NO.trunc_error, Witness.witnessC_tail1]
  have htrne : NO.truncOp 1 NO.witnessC ≠ NO.diagOp NO.witnessC := by
    intro heq
    have h0 := (truncOp_eq_diagOp_iff_tailWeightSq_eq_zero 1 NO.witnessC).mp heq
    rw [Witness.witnessC_tail1] at h0
    norm_num at h0
  exact ⟨hnotbridge, hbar, hrate, Witness.witnessC_tail1, herr, htrne⟩

end

end ChemRelation
