/-
  Individual relation statements for the BO ↔ ERI-symmetry study.

  Everything is relative to the candidate space of `report.json`, to the carrier
  convention `ChemRelation.bp1_carrier` (BP-1) and to the bridge premises recorded
  there.  Two groups of statements:

  * **(A) distinguishability.**  The left's energy gap and the right's two-electron
    integral are energy-valued two-slot functions with *opposite* character under the
    exchange of the two slots: `gap` is odd (`gap_antisymm`), `eri` is even
    (`ERISYM.exchangePairs`).  Consequently the identification bridge BP-2
    (`GapEqualsERI`) forces every integral to vanish (`eri_eq_zero_of_identification`),
    hence is refutable whenever the ERI data is nontrivial (`no_identification`), and
    it would moreover empty the left's single-surface domain
    (`identification_empties_domain`, via the left's own `BO.crossing_excludes`).
  * **(B) conditional composition.**  Relabelling invariance of the left's domain
    (`domain_invariant`), its ERI-driven instance (`surface_map_of_eri`,
    `domain_invariant_of_eri`), and the *admissible* bridge BP-5, where the gap is a
    difference of diagonal Coulomb integrals (`eriModel_gap`).

  本文件给出逐条陈述与证明；`Proofs.lean` 把它们组装成主声明 `ChemRelation.Result`。
-/
import Definitions

namespace ChemRelation

open MeasureTheory

/-! ## (A) Swap characters and the refutation of BP-2 -/

/-- **S1 (swap-character dichotomy).**  An additive two-slot functional that is both even and
odd under the same slot exchange vanishes identically.  This is the abstract reason why a
symmetric object (a Coulomb integral) and an antisymmetric object (an adiabatic gap) cannot be
the same quantity.

同一个槽位交换下既偶又奇的二槽可加泛函恒为零——这是“对称的库仑积分”与“反对称的绝热能隙”
不可能相等的抽象理由。 -/
theorem swapCharacter_collapse {α : Type*} (F : α → α → ℝ)
    (hEven : ∀ a b, F a b = F b a) (hOdd : ∀ a b, F a b = - F b a) :
    ∀ a b, F a b = 0 := by
  intro a b
  have h1 := hEven a b
  have h2 := hOdd a b
  linarith

/-- **S2.**  The left gap is odd under exchange of the two state labels.  Proved from the left
interface's own `BO.gap_eq`, i.e. from the fact that the nuclear repulsion cancels in the
difference of two clamped-nuclei surfaces.

左侧能隙在两个态标签互换下变号；证明只用左侧接口自带的 `BO.gap_eq`（核排斥在曲面差中相消）。 -/
theorem gap_antisymm {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (n m : S) :
    (BO.gap M R n m).val = -(BO.gap M R m n).val := by
  rw [BO.gap_eq (M := M) R n m, BO.gap_eq (M := M) R m n]
  ring

/-- **S3.**  The left gap vanishes on the diagonal. -/
theorem gap_self {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (n : S) :
    (BO.gap M R n n).val = 0 := by
  rw [BO.gap_eq (M := M) R n n]
  ring

/-- **S4 (parity dichotomy, concrete form).**  For one and the same pair of state labels the
left quantity is odd and the right quantity is even.

同一对态标签上：左侧量反号、右侧量不变。 -/
theorem parity_dichotomy {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (n m : ι × ι) :
    (BO.gap M R n m).val = -(BO.gap M R m n).val ∧
      ERISYM.eri μ χ (n, m) = ERISYM.eri μ χ (m, n) :=
  ⟨gap_antisymm M R n m, ERISYM.exchangePairs μ χ n m (hInt (n, m))⟩

/-- **S5 (BP-2 forces zero).**  If the identification bridge BP-2 holds at some geometry, then
every two-electron integral of the data vanishes.

若等同桥 BP-2 在某构型处成立，则该数据的全部双电子积分为零。 -/
theorem eri_eq_zero_of_identification {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (h : GapEqualsERI M μ χ R) :
    ∀ q : ERISYM.Quartet ι, ERISYM.eri μ χ q = 0 := by
  intro q
  obtain ⟨a, b⟩ := q
  have h1 : (BO.gap M R a b).val = ERISYM.eri μ χ (a, b) := h a b
  have h2 : (BO.gap M R b a).val = ERISYM.eri μ χ (b, a) := h b a
  have hsym : ERISYM.eri μ χ (a, b) = ERISYM.eri μ χ (b, a) :=
    ERISYM.exchangePairs μ χ a b (hInt (a, b))
  have hanti := gap_antisymm M R a b
  linarith

/-- **S6 (main).**  No clamped-nuclei model can have its adiabatic gap equal to a nontrivial
two-electron integral at a fixed geometry: BP-2 is refuted on the whole candidate space.

任何固定核模型都不可能在某构型处让绝热能隙等于非平凡的双电子积分：BP-2 在整个候选空间被反驳。 -/
theorem no_identification {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (hnz : ∃ q : ERISYM.Quartet ι, ERISYM.eri μ χ q ≠ 0) :
    ¬ GapEqualsERI M μ χ R := by
  rintro h
  obtain ⟨q, hq⟩ := hnz
  exact hq (eri_eq_zero_of_identification M μ χ R hInt h q)

/-- **S7 (the refutation is chemically fatal).**  Under BP-2 every relevant distinct pair would
have zero gap, so by the left interface's own `BO.crossing_excludes` the single-surface domain
would be empty — BP-2 is not merely false, it destroys the left theory.

在 BP-2 之下任何相关且互异的态对能隙都为零，于是按左侧自带的 `BO.crossing_excludes`，
单曲面域将为空——BP-2 不只是假的，它会让左侧理论失去意义。 -/
theorem identification_empties_domain {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (R : Geom)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    (h : GapEqualsERI M μ χ R) {n m : ι × ι}
    (hr : M.relevant R n m) (hne : m ≠ n) (ε tol : ℝ) :
    ¬ BO.SingleSurface M n ε tol := by
  have hzero : (BO.gap M R n m).val = 0 := by
    have h1 : (BO.gap M R n m).val = ERISYM.eri μ χ (n, m) := h n m
    have h2 : ERISYM.eri μ χ (n, m) = 0 :=
      eri_eq_zero_of_identification M μ χ R hInt h (n, m)
    linarith
  exact BO.crossing_excludes (M := M) (n := n) (m := m) (ε := ε) (tol := tol) R hr hne hzero

/-! ## (B) The admissible bridge and the conditional composition -/

/-- **S8.**  Relabelling a state by `σ` rescales no gap, provided the surface is `σ`-invariant. -/
theorem gap_map {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (σ : S → S)
    (hsurf : ∀ n : S, BO.surface M R (σ n) = BO.surface M R n) (n m : S) :
    (BO.gap M R (σ n) (σ m)).val = (BO.gap M R n m).val := by
  have h1 : (BO.gap M R (σ n) (σ m)).val
      = (BO.surface M R (σ m)).val - (BO.surface M R (σ n)).val := rfl
  have h2 : (BO.gap M R n m).val
      = (BO.surface M R m).val - (BO.surface M R n).val := rfl
  rw [h1, h2, hsurf m, hsurf n]

/-- **S9.**  The same for the nonadiabaticity `η`, provided the coupling magnitudes are
`σ`-invariant. -/
theorem eta_map {Geom S : Type*} (M : BO.Model Geom S) (R : Geom) (σ : S → S)
    (hsurf : ∀ n : S, BO.surface M R (σ n) = BO.surface M R n)
    (hcoup : ∀ n m : S,
      (M.couplingMagnitude R (σ n) (σ m)).val = (M.couplingMagnitude R n m).val)
    (n m : S) : BO.eta M R (σ n) (σ m) = BO.eta M R n m := by
  unfold BO.eta
  rw [gap_map M R σ hsurf n m, hcoup n m]

/-- **S10.**  A label permutation that preserves the surface, the coupling magnitudes and the
relevance selection is a symmetry of the left's single-surface domain predicate.

保持曲面、耦合模长与相关态选择不变的标签置换，是左侧单曲面域谓词的对称性。 -/
theorem domain_invariant {Geom S : Type*} (M : BO.Model Geom S) (σ : Equiv.Perm S)
    (hsurf : ∀ (R : Geom) (n : S), BO.surface M R (σ n) = BO.surface M R n)
    (hcoup : ∀ (R : Geom) (n m : S),
      (M.couplingMagnitude R (σ n) (σ m)).val = (M.couplingMagnitude R n m).val)
    (hrel : ∀ (R : Geom) (n m : S), M.relevant R (σ n) (σ m) ↔ M.relevant R n m)
    (n : S) (ε tol : ℝ) :
    BO.SingleSurface M (σ n) ε tol ↔ BO.SingleSurface M n ε tol := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    intro R m hr hne
    have hr' : M.relevant R (σ n) (σ m) := (hrel R n m).2 hr
    have hne' : σ m ≠ σ n := fun he => hne (σ.injective he)
    obtain ⟨g1, g2⟩ := h.2.2 R (σ m) hr' hne'
    refine ⟨?_, ?_⟩
    · rw [gap_map M R σ (hsurf R) n m] at g1
      exact g1
    · rw [eta_map M R σ (hsurf R) (hcoup R) n m] at g2
      exact g2
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    intro R m hr hne
    have hr' : M.relevant R n (σ.symm m) := by
      have h1 : M.relevant R (σ n) (σ (σ.symm m)) := by
        rwa [Equiv.apply_symm_apply]
      exact (hrel R n (σ.symm m)).1 h1
    have hne' : σ.symm m ≠ n := by
      intro hh
      apply hne
      rw [← hh, Equiv.apply_symm_apply]
    obtain ⟨g1, g2⟩ := h.2.2 R (σ.symm m) hr' hne'
    have hgm : (BO.gap M R (σ n) m).val = (BO.gap M R n (σ.symm m)).val := by
      have hh := gap_map M R σ (hsurf R) n (σ.symm m)
      rwa [Equiv.apply_symm_apply] at hh
    have hem : BO.eta M R (σ n) m = BO.eta M R n (σ.symm m) := by
      have hh := eta_map M R σ (hsurf R) (hcoup R) n (σ.symm m)
      rwa [Equiv.apply_symm_apply] at hh
    refine ⟨?_, ?_⟩
    · rw [hgm]
      exact g1
    · rw [hem]
      exact g2

/-- **S11.**  An ERI-built surface (BP-3) is invariant under every label action whose orbits lie
in the eightfold list — this is where the right theory's main theorem `ERISYM.valueOnVariants`
enters.

由双电子积分构成的曲面（BP-3）在“轨道落在八重列表内”的任何标签作用下不变；
此处用到右侧主定理 `ERISYM.valueOnVariants`。 -/
theorem surface_map_of_eri {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ERISYM.Quartet ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ)
    (Φ : Geom → ℝ → ℝ) (hΦ : SurfaceFromERI M μ χ Φ)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    {G : Type*} [Group G] [MulAction G (ERISYM.Quartet ι)]
    (hact : ∀ (g : G) (q : ERISYM.Quartet ι), g • q ∈ ERISYM.variants q)
    (g : G) (R : Geom) (q : ERISYM.Quartet ι) :
    BO.surface M R (g • q) = BO.surface M R q := by
  have h : ERISYM.eri μ χ (g • q) = ERISYM.eri μ χ q :=
    ERISYM.valueOnVariants μ χ q (g • q) (hInt q) (hact g q)
  rw [hΦ R (g • q), hΦ R q, h]

/-- **S12 (conditional composition).**  If the left energetics are ERI-built (BP-3) and the
coupling magnitudes and relevance selection are orbit-invariant (BP-4a/BP-4b), then the ERI
relabelling group — whose orbits have at most eight elements
(`ERISYM.variantCount_le`) — is a symmetry of the left's single-surface domain.

若左侧能学量由双电子积分构成（BP-3）、耦合模长与相关态选择在轨道上不变（BP-4a/BP-4b），
则右侧的重标号群（轨道至多八个元素，`ERISYM.variantCount_le`）是左侧单曲面域的对称群。 -/
theorem domain_invariant_of_eri {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ERISYM.Quartet ι)) (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ)
    (Φ : Geom → ℝ → ℝ) (hΦ : SurfaceFromERI M μ χ Φ)
    (hInt : ∀ q : ERISYM.Quartet ι,
      Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ))
    {G : Type*} [Group G] [MulAction G (ERISYM.Quartet ι)]
    (hact : ∀ (g : G) (q : ERISYM.Quartet ι), g • q ∈ ERISYM.variants q)
    (hcoup : ∀ (g : G) (R : Geom) (n m : ERISYM.Quartet ι),
      (M.couplingMagnitude R (g • n) (g • m)).val = (M.couplingMagnitude R n m).val)
    (hrel : ∀ (g : G) (R : Geom) (n m : ERISYM.Quartet ι),
      M.relevant R (g • n) (g • m) ↔ M.relevant R n m)
    (g : G) (q : ERISYM.Quartet ι) (ε tol : ℝ) :
    BO.SingleSurface M (g • q) ε tol ↔ BO.SingleSurface M q ε tol := by
  have hq : (smulPerm g) q = g • q := rfl
  have h := domain_invariant M (smulPerm g)
    (fun R n => surface_map_of_eri M μ χ Φ hΦ hInt hact g R n)
    (fun R n m => hcoup g R n m)
    (fun R n m => hrel g R n m) q ε tol
  rw [hq] at h
  exact h

/-- **S13.**  The model `eriModel` satisfies the admissible bridge BP-5. -/
theorem eriModel_isDiagonal {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) : EnergyIsDiagonalERI (eriModel μ χ) μ χ := by
  intro R a
  exact ⟨rfl, rfl⟩

/-- **S14.**  In the ERI-built model the left gap is a *difference* of diagonal Coulomb
integrals — hence odd, and hence never equal to a single integral.  This is the form in which
the two theories do compose.

在积分构成模型里，左侧能隙是两对角库仑积分之差——因此是奇的，因此永远不等于单个积分值。
这是两理论真正可以组合的形式。 -/
theorem eriModel_gap {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) (a b : ι × ι) :
    (BO.gap (eriModel μ χ) () a b).val
      = ERISYM.eri μ χ (b, b) - ERISYM.eri μ χ (a, a) := by
  rw [BO.gap_eq (M := eriModel μ χ) () a b]
  rfl

/-- **S16 (sharpness).**  The identification bridge BP-2 is *not* unsatisfiable: if the ERI data
is trivial (every integral vanishes) the constant model satisfies it.  Together with S6 this
characterises BP-2 exactly: it holds if and only if the two-electron integrals all vanish.

等同桥 BP-2 并非不可满足：若积分数据平凡（全部积分为零），常值模型即满足它。
与 S6 合起来恰好刻画 BP-2：它成立当且仅当全部双电子积分为零。 -/
theorem identification_trivial_case {ι X Geom : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) (R : Geom)
    (hzero : ∀ q : ERISYM.Quartet ι, ERISYM.eri μ χ q = 0) :
    GapEqualsERI (zeroModel Geom (ι × ι)) μ χ R := by
  intro a b
  have hg : (BO.gap (zeroModel Geom (ι × ι)) R a b).val = 0 := by
    rw [BO.gap_eq (M := zeroModel Geom (ι × ι)) R a b]
    simp [zeroModel]
  rw [hg, hzero (a, b)]

/-! ## Non-vacuity -/

/-- **S15 (concrete witness).**  Both sides are individually satisfiable and nontrivial at the
same time: the concrete model `demoModel` has a nonempty single-surface domain and a nonzero
gap, the right theory's own `ERISYM.distinctIntegralWitness` supplies real orbitals and a
measure with `(ff|ff) = 0` and `(ff|tt) = 1`.  Hence neither side of the refutation is vacuous.

两侧都可同时满足且非平凡：具体模型 `demoModel` 的单曲面域非空、能隙非零；右侧自带的
`ERISYM.distinctIntegralWitness` 给出实轨道与测度使 `(ff|ff)=0`、`(ff|tt)=1`。
因此反驳的两侧都不是空的。 -/
theorem nonvacuous_witness :
    ∃ (M : BO.Model Unit (Bool × Bool)) (μ : Measure ℝ) (χ : Bool → ℝ → ℝ),
      (∀ q : ERISYM.Quartet Bool,
        Integrable (Function.uncurry (ERISYM.integrand χ q)) (μ.prod μ)) ∧
      (∃ a b : Bool × Bool, (BO.gap M () a b).val ≠ 0) ∧
      (∃ q : ERISYM.Quartet Bool, ERISYM.eri μ χ q ≠ 0) ∧
      BO.SingleSurface M (false, false) 1 1 ∧
      ERISYM.Eightfold (ERISYM.eri μ χ) (false, false) (true, true) := by
  obtain ⟨μ, χ, hInt, _hzero, hone, h8⟩ := ERISYM.distinctIntegralWitness
  refine ⟨demoModel, μ, χ, hInt, ?_, ?_, ?_, h8⟩
  · refine ⟨(false, false), (true, true), ?_⟩
    rw [BO.gap_eq (M := demoModel) () (false, false) (true, true)]
    simp [demoModel]
    norm_num
  · refine ⟨((false, false), (true, true)), ?_⟩
    rw [hone]
    norm_num
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro R m _ hne
    have hgap : (BO.gap demoModel R (false, false) m).val
        = (if m.1 then (2 : ℝ) else 0) + (if m.2 then (1 : ℝ) else 0) := by
      rw [BO.gap_eq (M := demoModel) R (false, false) m]
      simp [demoModel]
    have heta : BO.eta demoModel R (false, false) m = 0 := by
      unfold BO.eta
      simp [demoModel]
    refine ⟨?_, by rw [heta]; norm_num⟩
    rw [hgap]
    rcases m with ⟨b1, b2⟩
    cases b1 <;> cases b2 <;> simp_all

end ChemRelation