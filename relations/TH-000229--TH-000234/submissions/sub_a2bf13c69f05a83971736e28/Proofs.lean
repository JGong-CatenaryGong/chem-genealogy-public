import Definitions
import Mathlib.Tactic

/-!
# Proofs for the relation between TH-000229 (`NO`) and TH-000234 (`RIMCONF`)

All proofs use the accepted endpoint interfaces imported through
`Proofs.LeftInterface` and `Proofs.RightInterface`.  The main theorem `result`
establishes `ResultStatement` under the explicit domain–funnel bridge
`bridgePremise` (`BP1`), Left's ordering assumption `NO.OrderedWeights` (`BP4`),
and Right's model/rate assumptions carried by `M` and `0 < A`, `0 < kB`, `0 < T` (`BP3`).
-/

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-- Discarded weight is a sum of nonnegative terms, hence nonnegative. -/
lemma tailWeightSq_nonneg {n : ℕ} (k : ℕ) (c : Fin n → ℝ) :
    0 ≤ NO.tailWeightSq k c := by
  unfold NO.tailWeightSq
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Membership in `coeffSupport c` is positivity of the natural occupation
    `NO.natOcc c i = 2 * c i ^ 2` (uses nonnegativity of natural occupations). -/
lemma mem_coeffSupport_iff_natOcc_pos {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    i ∈ coeffSupport c ↔ 0 < NO.natOcc c i := by
  change c i ≠ 0 ↔ 0 < NO.natOcc c i
  have hnonneg : 0 ≤ NO.natOcc c i := NO.natOcc_nonneg c i
  unfold NO.natOcc at hnonneg ⊢
  constructor
  · intro h
    have hsq : 0 < c i ^ 2 := sq_pos_of_ne_zero h
    linarith
  · intro h hzero
    rw [hzero] at h
    norm_num at h

/-- Pure algebra of the symbol mapping: the discarded tail domain has empty
    overlap with the coefficient support iff the discarded weight vanishes. -/
lemma tailDomain_inter_support_empty_iff {n : ℕ} (k : ℕ) (c : Fin n → ℝ) :
    tailDomain k ∩ coeffSupport c = ∅ ↔ NO.tailWeightSq k c = 0 := by
  classical
  constructor
  · intro h
    unfold NO.tailWeightSq
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : (i : ℕ) < k
    · simp [hi]
    · have hki : k ≤ (i : ℕ) := Nat.le_of_not_gt hi
      have hci : c i = 0 := by
        by_contra hne
        have hmem : i ∈ tailDomain k ∩ coeffSupport c := by
          simp [tailDomain, coeffSupport, hki, hne]
        rw [h] at hmem
        simp at hmem
      simp [hi, hci]
  · intro ht
    have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (if (i : ℕ) < k then (0 : ℝ) else c i ^ 2) = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ (if (i : ℕ) < k then (0 : ℝ) else c i ^ 2) := by
        intro j _
        split_ifs <;> positivity
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp ht
    ext i
    constructor
    · intro hmem
      exfalso
      have hki : k ≤ (i : ℕ) := hmem.1
      have hci : c i ≠ 0 := hmem.2
      have hi : ¬ (i : ℕ) < k := Nat.not_lt_of_ge hki
      have hterm := hterms i (Finset.mem_univ i)
      simp only [hi, ite_false] at hterm
      exact hci (sq_eq_zero_iff.mp hterm)
    · intro hfalse
      simp at hfalse

/-- Positivity of discarded weight iff the discarded tail meets the support. -/
lemma tailWeightSq_pos_iff_overlap_nonempty {n : ℕ} (k : ℕ) (c : Fin n → ℝ) :
    0 < NO.tailWeightSq k c ↔ (tailDomain k ∩ coeffSupport c).Nonempty := by
  have hnonneg := tailWeightSq_nonneg k c
  have hiff := tailDomain_inter_support_empty_iff k c
  rw [Set.nonempty_iff_ne_empty]
  constructor
  · intro hpos hempty
    have h0 : NO.tailWeightSq k c = 0 := hiff.mp hempty
    rw [h0] at hpos
    exact (lt_irrefl 0) hpos
  · intro hne
    by_contra hnot
    have hz : NO.tailWeightSq k c = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
    exact hne (hiff.mpr hz)

/-- Exact operator equality of truncation with the principal expansion is
    equivalent to vanishing discarded weight (via `NO.trunc_error` and `NO.hsSq_eq_zero`). -/
lemma truncOp_eq_diagOp_iff_tailWeightSq_eq_zero {n : ℕ} (k : ℕ) (c : Fin n → ℝ) :
    NO.truncOp k c = NO.diagOp c ↔ NO.tailWeightSq k c = 0 := by
  have hz := NO.hsSq_eq_zero (NO.diagOp c - NO.truncOp k c)
  rw [NO.trunc_error c k] at hz
  rw [hz, sub_eq_zero]
  exact eq_comm

/-- Arrhenius rate vanishes iff the extended barrier is `⊤`, for `A > 0`
    (independently of the sign of `kB` and `T`, since `exp` is everywhere positive). -/
lemma rateConstant_eq_zero_iff_top {A kB T : ℝ} (hA : 0 < A) (B : WithTop ℝ) :
    RIMCONF.rateConstant A kB T B = 0 ↔ B = ⊤ := by
  constructor
  · intro hrate
    by_contra htop
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hb, RIMCONF.rateConstant_coe] at hrate
    exact (mul_ne_zero (ne_of_gt hA) (Real.exp_pos _).ne') hrate
  · intro htop
    rw [htop, RIMCONF.rateConstant_top]

/-- Model-level rate vanishing iff `domainBarrier = ⊤` for `A > 0`. -/
lemma domainRate_eq_zero_iff_barrier_top {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    {A kB T : ℝ} (hA : 0 < A) (D : Set Q) :
    RIMCONF.domainRate M A kB T D = 0 ↔ RIMCONF.domainBarrier M D = ⊤ :=
  rateConstant_eq_zero_iff_top hA (RIMCONF.domainBarrier M D)

/-- Strictly positive rate for a finite (`≠ ⊤`) barrier when `A > 0`. -/
lemma domainRate_pos_of_barrier_ne_top {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    {A kB T : ℝ} (hA : 0 < A) {D : Set Q}
    (hB : RIMCONF.domainBarrier M D ≠ ⊤) :
    0 < RIMCONF.domainRate M A kB T D := by
  have hr : RIMCONF.domainRate M A kB T D ≠ 0 := by
    intro h0
    exact hB ((domainRate_eq_zero_iff_barrier_top M hA D).mp h0)
  have hle : 0 ≤ RIMCONF.domainRate M A kB T D :=
    RIMCONF.rateConstant_nonneg (le_of_lt hA) kB T (RIMCONF.domainBarrier M D)
  exact lt_of_le_of_ne hle (Ne.symm hr)

/-- Under `M`'s own assumption `F(q) ≥ FR` on `Dsol`, any accessible domain
    `D ⊆ Dsol` has extended barrier bounded below by `(0 : WithTop ℝ)`. -/
lemma domainBarrier_nonneg {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    {D : Set Q} (hDsub : D ⊆ M.Dsol) :
    (0 : WithTop ℝ) ≤ RIMCONF.domainBarrier M D := by
  by_cases hne : (D ∩ M.C).Nonempty
  · unfold RIMCONF.domainBarrier RIMCONF.barrier
    have himg : (((fun q => ((M.F q - M.FR : ℝ) : WithTop ℝ)) '' (D ∩ M.C)).Nonempty) := by
      rcases hne with ⟨q0, hq0⟩
      exact ⟨_, q0, hq0, rfl⟩
    apply le_csInf himg
    rintro x ⟨q, hq, rfl⟩
    have hF : M.FR ≤ M.F q := M.energy_ge_reference q (hDsub hq.1)
    have h0 : (0 : ℝ) ≤ M.F q - M.FR := sub_nonneg.mpr hF
    simpa using (WithTop.coe_le_coe.mpr h0)
  · have hempty : D ∩ M.C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have htop : RIMCONF.domainBarrier M D = ⊤ := by
      unfold RIMCONF.domainBarrier
      exact RIMCONF.barrier_eq_top_of_empty M.F M.FR hempty
    rw [htop]
    exact le_top

/-- Nested tail domains shrink as `k` increases. -/
lemma tailDomain_subset (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    tailDomain (n := n) k₂ ⊆ tailDomain (n := n) k₁ := by
  intro i hi
  exact le_trans hk hi

/-- Left's discarded tail weight is antitone in the truncation rank `k`. -/
lemma tailWeightSq_antitone {n : ℕ} (c : Fin n → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    NO.tailWeightSq k₂ c ≤ NO.tailWeightSq k₁ c := by
  unfold NO.tailWeightSq
  apply Finset.sum_le_sum
  intro i _
  by_cases h₁ : (i : ℕ) < k₁
  · have h₂ : (i : ℕ) < k₂ := lt_of_lt_of_le h₁ hk
    simp [h₁, h₂]
  · by_cases h₂ : (i : ℕ) < k₂
    · simpa [h₁, h₂] using sq_nonneg (c i)
    · simp [h₁, h₂]

/-- Monotone regime comparison as the retained rank increases (`k₁ ≤ k₂`):
    the discarded weight `NO.tailWeightSq` decreases, while Right's funnel barrier
    on the shrinking tail domain increases and the corresponding Arrhenius rate
    decreases.  This composes `NO` tail decay with `RIMCONF.barrier_le_of_subset`
    and `RIMCONF.rateConstant_antitone`. -/
theorem tailRegime_antitone_barrier_rate {n : ℕ} (F : Fin n → ℝ) (FR : ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (c : Fin n → ℝ)
    (hF : ∀ q, FR ≤ F q) {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    NO.tailWeightSq k₂ c ≤ NO.tailWeightSq k₁ c ∧
    RIMCONF.barrier F FR (tailDomain k₁) (coeffSupport c) ≤
      RIMCONF.barrier F FR (tailDomain k₂) (coeffSupport c) ∧
    RIMCONF.rateConstant A kB T
        (RIMCONF.barrier F FR (tailDomain k₂) (coeffSupport c)) ≤
      RIMCONF.rateConstant A kB T
        (RIMCONF.barrier F FR (tailDomain k₁) (coeffSupport c)) := by
  have hbar : RIMCONF.barrier F FR (tailDomain k₁) (coeffSupport c) ≤
      RIMCONF.barrier F FR (tailDomain k₂) (coeffSupport c) := by
    by_cases hne : (tailDomain k₂ ∩ coeffSupport c).Nonempty
    · exact RIMCONF.barrier_le_of_subset F FR (tailDomain_subset n hk) hne
        (fun q _ => hF q)
    · have hempty : tailDomain k₂ ∩ coeffSupport c = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      rw [RIMCONF.barrier_eq_top_of_empty F FR hempty]
      exact le_top
  exact ⟨tailWeightSq_antitone c hk, hbar,
    RIMCONF.rateConstant_antitone hA hkB hT hbar⟩

/-- **Proof of the primary conditional composition.** -/
theorem result {n : ℕ} (M : RIMCONF.ConfinementModel (Fin n))
    (c : Fin n → ℝ) (k : ℕ) {A kB T : ℝ}
    (hc : NO.OrderedWeights c) (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T)
    (hbridge : bridgePremise M c k) :
    ResultStatement M c k A kB T := by
  obtain ⟨hDagg, hC⟩ := hbridge
  have hInter : M.Dagg ∩ M.C = tailDomain k ∩ coeffSupport c := by
    rw [hDagg, hC]
  have h0 : ∀ i : Fin n, i ∈ coeffSupport c ↔ 0 < NO.natOcc c i :=
    fun i => mem_coeffSupport_iff_natOcc_pos c i
  have h1 : M.Dagg ∩ M.C = ∅ ↔ NO.tailWeightSq k c = 0 := by
    rw [hInter]
    exact tailDomain_inter_support_empty_iff k c
  have h2 : NO.tailWeightSq k c = 0 ↔ NO.truncOp k c = NO.diagOp c :=
    (truncOp_eq_diagOp_iff_tailWeightSq_eq_zero k c).symm
  have h3 : NO.tailWeightSq k c = 0 ↔
      NO.hsSq (NO.diagOp c - NO.truncOp k c) = 0 := by
    rw [← NO.trunc_error c k]
  have h4 : M.Dagg ∩ M.C = ∅ ↔ RIMCONF.domainBarrier M M.Dagg = ⊤ := by
    constructor
    · intro hempty
      unfold RIMCONF.domainBarrier
      exact RIMCONF.barrier_eq_top_of_empty M.F M.FR hempty
    · intro htop
      by_contra hne
      have hne' : (M.Dagg ∩ M.C).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      exact (RIMCONF.barrier_finite_of_nonempty M M.Dagg_subset_Dsol hne') htop
  have h5 : RIMCONF.domainBarrier M M.Dagg = ⊤ ↔
      RIMCONF.domainRate M A kB T M.Dagg = 0 :=
    (domainRate_eq_zero_iff_barrier_top M hA M.Dagg).symm
  unfold ResultStatement
  refine ⟨h0, h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro hempty
    have htail0 : NO.tailWeightSq k c = 0 := h1.mp hempty
    have htrunc : NO.truncOp k c = NO.diagOp c := h2.mp htail0
    have herr0 : NO.hsSq (NO.diagOp c - NO.truncOp k c) = 0 := h3.mp htail0
    have hrank_t : NO.RankLe (NO.truncOp k c) k := NO.rank_truncOp_le c k
    have hrank_d : NO.RankLe (NO.diagOp c) k := by
      rw [← htrunc]
      exact hrank_t
    have hBtop : RIMCONF.domainBarrier M M.Dagg = ⊤ := h4.mp hempty
    have hrate0 : RIMCONF.domainRate M A kB T M.Dagg = 0 := h5.mp hBtop
    have hpath : ¬ ∃ γ : ℝ → Fin n, Continuous γ ∧ (∀ t, γ t ∈ M.Dagg) ∧ ∃ t, γ t ∈ M.C :=
      RIMCONF.no_path_from_agg_reaches_C M hempty
    exact ⟨htrunc, herr0, hrank_d, hBtop, hrate0, hpath⟩
  · intro hne
    have htail_ne : NO.tailWeightSq k c ≠ 0 := by
      intro h0
      exact (Set.nonempty_iff_ne_empty.mp hne) (h1.mpr h0)
    have htail_pos : 0 < NO.tailWeightSq k c :=
      lt_of_le_of_ne (tailWeightSq_nonneg k c) (Ne.symm htail_ne)
    have herr_pos : 0 < NO.hsSq (NO.diagOp c - NO.truncOp k c) := by
      rw [NO.trunc_error]
      exact htail_pos
    have htrunc_ne : NO.truncOp k c ≠ NO.diagOp c := fun heq => htail_ne (h2.mpr heq)
    have h_all_pos : ∀ X : NO.CoeffOp n, NO.RankLe X k →
        0 < NO.hsSq (NO.diagOp c - X) := by
      intro X hX
      exact lt_of_lt_of_le htail_pos (NO.optimal_unnormalized c hc k X hX)
    have h_all_ne : ∀ X : NO.CoeffOp n, NO.RankLe X k → X ≠ NO.diagOp c := by
      intro X hX heq
      have hpos := h_all_pos X hX
      rw [heq] at hpos
      simp [NO.hsSq] at hpos
    have hrank_diag_not : ¬ NO.RankLe (NO.diagOp c) k := by
      intro hrk
      exact h_all_ne (NO.diagOp c) hrk rfl
    have hB_ne_top : RIMCONF.domainBarrier M M.Dagg ≠ ⊤ :=
      RIMCONF.barrier_finite_of_nonempty M M.Dagg_subset_Dsol hne
    have hB_nonneg : (0 : WithTop ℝ) ≤ RIMCONF.domainBarrier M M.Dagg :=
      domainBarrier_nonneg M M.Dagg_subset_Dsol
    have hrate_pos : 0 < RIMCONF.domainRate M A kB T M.Dagg :=
      domainRate_pos_of_barrier_ne_top M hA hB_ne_top
    have hB_mono : RIMCONF.domainBarrier M M.Dsol ≤ RIMCONF.domainBarrier M M.Dagg :=
      RIMCONF.barrier_agg_ge_sol M hne
    have hrate_mono : RIMCONF.domainRate M A kB T M.Dagg ≤
        RIMCONF.domainRate M A kB T M.Dsol :=
      RIMCONF.rate_agg_le_sol M hA hkB hT
    exact ⟨htail_pos, herr_pos, htrunc_ne, h_all_pos, h_all_ne, hrank_diag_not,
      hB_ne_top, hB_nonneg, hrate_pos, hB_mono, hrate_mono⟩

/-- If `F(q) - FR = b` on a nonempty funnel overlap `D ∩ C`, the barrier infimum
    in `WithTop ℝ` equals `↑b`. -/
lemma barrier_eq_const_of_mem_eq {Q : Type*} (F : Q → ℝ) (FR b : ℝ)
    {D C : Set Q} (hne : (D ∩ C).Nonempty)
    (hconst : ∀ q ∈ D ∩ C, F q - FR = b) :
    RIMCONF.barrier F FR D C = (b : WithTop ℝ) := by
  obtain ⟨q0, hq0⟩ := hne
  unfold RIMCONF.barrier
  have hS : ((fun q => ((F q : WithTop ℝ) - (FR : WithTop ℝ))) '' (D ∩ C)) =
      ({(b : WithTop ℝ)} : Set (WithTop ℝ)) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      simp only [Set.mem_singleton_iff]
      exact_mod_cast hconst q hq
    · intro hx
      have hxb : x = (b : WithTop ℝ) := Set.mem_singleton_iff.mp hx
      subst hxb
      refine ⟨q0, hq0, ?_⟩
      change ((F q0 : WithTop ℝ) - (FR : WithTop ℝ)) = (b : WithTop ℝ)
      exact_mod_cast hconst q0 hq0
  rw [hS]
  simp

end

end ChemRelation
