/-
  Proofs.RightInterface — verbatim interface copy of the RIGHT endpoint.

  theory_no: TH-000035   version: 3   submission_id: sub_aa22abedb92d9875651ea52b
  repo_path: theories/TH-000035/v3/submissions/sub_aa22abedb92d9875651ea52b
  repo_commit: 7fa9cc647104ed1e527bec8c0da29d9171d2cdb5
  source module of the accepted artifact: `Theory` (namespace `QuantumYield`)

  【中文】本文件是右侧已接受形式化的接口副本：把该工件的全部源文件按依赖顺序原样
  拼接（去掉工件内部的模块内导入，保留全部外部导入）。所有声明名与签名保持原样。

  [English] Verbatim interface copy of the accepted RIGHT formalization: all source files of
  the artifact are concatenated in dependency order (artifact-internal module imports are
  dropped, every external import is kept). All declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.StatMech
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-! ### verbatim copy of `Definitions.lean` (source module of the accepted artifact) -/
/-
  Quantum Yield (TH-000035) — model definitions.

  Theory Card (zh): 对有限个并联一阶衰变通道，设各通道速率 k_i 非负且总速率
  Σ_i k_i>0，第 i 个通道的量子产率定义为 k_i/Σ_j k_j。则严格有 Σ_i Φ_i=1。
  The statement is a conservation identity of the declared parallel first-order
  network; branching with reversible steps, bimolecular quenching or
  concentration-dependent pathways is outside the model.

  Reused shared-kernel concepts (kernel-1.0.0):
    * `ChemLean.Kernel.QuantityConvention` (ChemLean.Kernel.Units) records the
      symbol / unit / reference convention;
    * `ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife`
      (ChemLean.Kernel.Kinetics) is applied to the declared total rate;
    * `ChemLean.Kernel.DiscreteEnsemble` (ChemLean.Kernel.StatMech) provides
      the normalised-probability interface used by the optional bridge.
  No kernel concept is locally redefined.
-/

open scoped BigOperators

namespace QuantumYield

/-! ### Shared-kernel convention -/

/-- Symbol, unit and reference-state convention of the declared network,
    recorded with the shared kernel `QuantityConvention`. -/
def yieldConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "Φ_i = k_i / Σ_j k_j"
  unit := "first-order rate constants k_i in one coherent inverse-time unit; Φ_i dimensionless"
  reference := "finite parallel first-order decay network of an excited-state population"

/-! ### Declared parallel first-order network -/

/-- A finite family of parallel first-order decay channels.  The card's two
    hypotheses are explicit fields (projections), not hidden typeclasses:
    `rate_nonneg : ∀ i, 0 ≤ rate i` and `total_pos : 0 < ∑ i, rate i`. -/
structure ParallelDecayNetwork (ι : Type*) [Fintype ι] where
  rate : ι → ℝ
  rate_nonneg : ∀ i, 0 ≤ rate i
  total_pos : 0 < ∑ i : ι, rate i

/-- Total decay rate $\sum_i k_i$ of the declared network. -/
noncomputable def totalRate {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) : ℝ :=
  ∑ i : ι, N.rate i

/-- Projection lemma: the card's strict positivity hypothesis holds for
    `totalRate`. -/
theorem totalRate_pos {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    0 < totalRate N := N.total_pos

/-- Quantum yield $\Phi_i = k_i / \sum_j k_j$ of channel `i`. -/
noncomputable def quantumYield {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : ℝ :=
  N.rate i / totalRate N

/-- The declared network has at least one channel: a positive total over an
    empty index set is impossible.  This is a derived fact, not an added
    hypothesis. -/
theorem index_nonempty {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    Nonempty ι := by
  rw [← Finset.univ_nonempty_iff]
  by_contra h
  have he : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hz : (∑ i : ι, N.rate i) = 0 := by
    change (Finset.univ : Finset ι).sum N.rate = 0
    rw [he]
    simp
  linarith [N.total_pos]

/-- The overall first-order half-life of the network is positive; reuses the
    kernel's `firstOrderHalfLife_pos` at the declared total rate. -/
theorem totalHalfLife_pos {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    0 < ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife (totalRate N) :=
  ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife_pos (totalRate_pos N)

end QuantumYield

/-! ### verbatim copy of `Statements.lean` (source module of the accepted artifact) -/
/-
  Quantum Yield (TH-000035) — proposition-level statements.

  These abbreviations package the Theory Card's claims in Prop form so that
  later relation analysis can consume them without unfolding the model.
  All proofs live under `Proofs/`; nothing here is axiomatic.
-/

namespace QuantumYield

/-- Card claim: the channel yields of the declared network sum to one. -/
abbrev YieldConservationStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι),
    (∑ i : ι, quantumYield N i) = 1

/-- Consequence of the card's nonnegativity hypothesis: each yield lies in
    $[0,1]$. -/
abbrev YieldBoundsStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) (i : ι),
    0 ≤ quantumYield N i ∧ quantumYield N i ≤ 1

/-- A channel has strictly positive yield exactly when its rate is strictly
    positive: the geometric / photochemical channel is open. -/
abbrev YieldPositivityStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) (i : ι),
    0 < quantumYield N i ↔ 0 < N.rate i

/-- **Card-level statement**: conservation identity, the bound coming from the
    nonnegativity hypothesis, and the strict-positivity characterisation. -/
abbrev QuantumYieldStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι),
    (∑ i : ι, quantumYield N i) = 1 ∧
    (∀ i : ι, 0 ≤ quantumYield N i ∧ quantumYield N i ≤ 1) ∧
    (∀ i : ι, 0 < quantumYield N i ↔ 0 < N.rate i)

end QuantumYield

/-! ### verbatim copy of `Proofs/Core.lean` (source module of the accepted artifact) -/
/-
  Quantum Yield (TH-000035) — core proofs.

  Main declaration: `QuantumYield.quantum_yield_theorem`.

  Proof structure (closed proofs only):
    1. `sum_quantumYield_eq_one` — distribute the common denominator over the
       finite sum and cancel it using `mul_inv_cancel₀` and strict positivity of
       the total rate; this is real algebra over a Finset, not a definitional
       unfolding.
    2. `rate_le_totalRate` — `Finset.single_le_sum` applied to the card's
       nonnegativity hypothesis, giving the bound on each individual yield.
    3. `quantumYield_pos_iff` — strict positivity of a quotient by a positive
       denominator.
    4. `sum_yields_eq_one_of_rates` — unpacking theorem: the network structure
       hides no extra hypothesis.
    5. `toEnsemble` and the bridge theorems — conditional reuse of the shared
       kernel's `DiscreteEnsemble` normalised probabilities, requiring strictly
       positive rates (an extra, explicitly declared bridge premise).
-/

namespace QuantumYield

/-! ### Conservation identity -/

/-- **Conservation identity**: $\sum_i \Phi_i = 1$ for the declared parallel
    first-order network. -/
theorem sum_quantumYield_eq_one {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    (∑ i : ι, quantumYield N i) = 1 := by
  unfold quantumYield
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simpa [totalRate] using (mul_inv_cancel₀ (ne_of_gt (totalRate_pos N)))

/-- **Unpacking theorem**: with the card's hypotheses as explicit arguments and
    no structure, the same identity holds.  Confirms the structure carries no
    hidden premises. -/
theorem sum_yields_eq_one_of_rates {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (hk : ∀ i, 0 ≤ k i) (htot : 0 < ∑ i : ι, k i) :
    (∑ i : ι, k i / (∑ j : ι, k j)) = 1 := by
  let N : ParallelDecayNetwork ι :=
    { rate := k, rate_nonneg := hk, total_pos := htot }
  simpa [quantumYield, totalRate, N] using (sum_quantumYield_eq_one N)

theorem yieldConservationStatement : YieldConservationStatement := by
  intro ι hι N
  exact sum_quantumYield_eq_one N

/-! ### Consequences of nonnegativity -/

/-- Each channel rate is at most the total rate, because all other channels
    have nonnegative rates. -/
theorem rate_le_totalRate {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : N.rate i ≤ totalRate N := by
  classical
  simpa [totalRate] using
    (Finset.single_le_sum (s := (Finset.univ : Finset ι)) (f := N.rate)
      (fun j _ => N.rate_nonneg j) (Finset.mem_univ i))

/-- Each yield is nonnegative. -/
theorem quantumYield_nonneg {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : 0 ≤ quantumYield N i := by
  unfold quantumYield
  exact div_nonneg (N.rate_nonneg i) (le_of_lt (totalRate_pos N))

/-- Each yield is at most one: the nonnegativity hypothesis of the card is
    load-bearing here. -/
theorem quantumYield_le_one {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : quantumYield N i ≤ 1 := by
  have hle := rate_le_totalRate N i
  have htot := totalRate_pos N
  unfold quantumYield
  have h := div_le_div_of_nonneg_right hle (le_of_lt htot)
  simpa [div_self (ne_of_gt htot)] using h

/-- Strict positivity of a yield is equivalent to strict positivity of the
    corresponding channel rate. -/
theorem quantumYield_pos_iff {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : 0 < quantumYield N i ↔ 0 < N.rate i := by
  unfold quantumYield
  exact div_pos_iff_of_pos_right (totalRate_pos N)

theorem yieldBoundsStatement : YieldBoundsStatement := by
  intro ι hι N i
  exact ⟨quantumYield_nonneg N i, quantumYield_le_one N i⟩

theorem yieldPositivityStatement : YieldPositivityStatement := by
  intro ι hι N i
  exact quantumYield_pos_iff N i

/-! ### Primary declaration -/

/-- **Primary declaration.**  Card-level statement of quantum-yield
    conservation, proved from explicit card hypotheses. -/
theorem quantum_yield_theorem : QuantumYieldStatement := by
  intro ι hι N
  constructor
  · exact sum_quantumYield_eq_one N
  constructor
  · intro i
    exact ⟨quantumYield_nonneg N i, quantumYield_le_one N i⟩
  · intro i
    exact quantumYield_pos_iff N i

/-! ### Conditional bridge to the shared kernel's discrete ensemble -/

/-- Kernel `DiscreteEnsemble` requires strictly positive degeneracies, so the
    bridge is available only for networks whose every rate is strictly positive.
    `energy := 0`, `degeneracy := rate`, `beta := 1` make the Boltzmann weight
    equal to the channel rate. -/
noncomputable def toEnsemble {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (hpos : ∀ i, 0 < N.rate i) : ChemLean.Kernel.DiscreteEnsemble ι where
  energy := fun _ => 0
  degeneracy := N.rate
  degeneracy_pos := hpos
  beta := 1
  beta_pos := by norm_num
  nonempty := index_nonempty N

theorem toEnsemble_boltzmannWeight {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (hpos : ∀ i, 0 < N.rate i) (i : ι) :
    (toEnsemble N hpos).boltzmannWeight i = N.rate i := by
  simp [toEnsemble, ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight]

theorem toEnsemble_partitionFunction {ι : Type*} [Fintype ι]
    (N : ParallelDecayNetwork ι) (hpos : ∀ i, 0 < N.rate i) :
    (toEnsemble N hpos).partitionFunction = totalRate N := by
  unfold ChemLean.Kernel.DiscreteEnsemble.partitionFunction totalRate
  apply Finset.sum_congr rfl
  intro i hi
  exact toEnsemble_boltzmannWeight N hpos i

/-- Under the strict-positivity bridge premise the declared quantum yield is
    exactly the kernel's normalised Boltzmann probability. -/
theorem quantumYield_eq_ensemble_prob {ι : Type*} [Fintype ι]
    (N : ParallelDecayNetwork ι) (hpos : ∀ i, 0 < N.rate i) (i : ι) :
    quantumYield N i = (toEnsemble N hpos).prob i := by
  unfold quantumYield ChemLean.Kernel.DiscreteEnsemble.prob
  rw [toEnsemble_boltzmannWeight N hpos i, toEnsemble_partitionFunction N hpos]

/-- Conservation via the shared kernel's `sum_prob_eq_one` (conditional on the
    bridge premise). -/
theorem sum_quantumYield_eq_one_via_kernel {ι : Type*} [Fintype ι]
    (N : ParallelDecayNetwork ι) (hpos : ∀ i, 0 < N.rate i) :
    (∑ i : ι, quantumYield N i) = 1 := by
  calc
    (∑ i : ι, quantumYield N i) = ∑ i : ι, (toEnsemble N hpos).prob i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact quantumYield_eq_ensemble_prob N hpos i
    _ = 1 := (toEnsemble N hpos).sum_prob_eq_one

end QuantumYield

/-! ### verbatim copy of `Proofs/Nontriviality.lean` (source module of the accepted artifact) -/
/-
  Quantum Yield (TH-000035) — nontriviality / non-vacuity checks.

  These are genuine checks (numeric evaluation of finite sums, a
  counterexample showing the strict-positivity hypothesis is load-bearing,
  and a kernel-bridge witness), not mere definitional unfoldings.
-/

namespace QuantumYield

/-- Concrete two-channel network: rates $k_0=1$, $k_1=2$, total rate $3$. -/
noncomputable def twoChannel : ParallelDecayNetwork (Fin 2) where
  rate := fun i => (i.val : ℝ) + 1
  rate_nonneg := by intro i; positivity
  total_pos := by norm_num [totalRate, Fin.sum_univ_two]

/-- Both rates of `twoChannel` are strictly positive, so the kernel bridge
    premise is satisfiable (non-vacuous). -/
theorem twoChannel_rate_pos : ∀ i : Fin 2, 0 < twoChannel.rate i := by
  intro i
  simp only [twoChannel]
  positivity

/-- Numerical witness: the two yields are $1/3$ and $2/3$, hence distinct;
    the model is inhabited and the yields are not all equal. -/
theorem witness_two_channels :
    quantumYield twoChannel 0 = (1 : ℝ) / 3 ∧
    quantumYield twoChannel 1 = (2 : ℝ) / 3 ∧
    quantumYield twoChannel 0 ≠ quantumYield twoChannel 1 := by
  norm_num [quantumYield, totalRate, twoChannel, Fin.sum_univ_two]

/-- Numerical conservation check for the concrete network, independent of the
    main theorem (evaluated by `norm_num` over `Fin 2`). -/
theorem witness_conservation_concrete :
    (∑ i : Fin 2, quantumYield twoChannel i) = 1 := by
  rw [Fin.sum_univ_two]
  norm_num [quantumYield, totalRate, twoChannel, Fin.sum_univ_two]

/-- Strict interior bounds in the concrete network: both yields lie strictly
    between zero and one. -/
theorem witness_yield_interior :
    0 < quantumYield twoChannel 0 ∧ quantumYield twoChannel 0 < 1 ∧
    0 < quantumYield twoChannel 1 ∧ quantumYield twoChannel 1 < 1 := by
  norm_num [quantumYield, totalRate, twoChannel, Fin.sum_univ_two]

/-- The strict-positivity hypothesis on the total rate is load-bearing: without
    it the same algebraic expression fails (all rates zero, total zero). -/
theorem conservation_requires_positive_total :
    ¬ (∀ {ι : Type} [Fintype ι] (k : ι → ℝ),
        (∀ i, 0 ≤ k i) → (∑ i : ι, k i / (∑ j : ι, k j)) = 1) := by
  intro h
  have hbad := h (ι := Fin 1) (fun _ => (0 : ℝ)) (by intro i; norm_num)
  norm_num [Fin.sum_univ_one] at hbad

/-- Kernel-bridge witness: the concrete network satisfies the strict-positivity
    bridge premise, its yields coincide with kernel probabilities, and the
    kernel's normalisation theorem applies. -/
theorem witness_kernel_bridge :
    quantumYield twoChannel 0 = (toEnsemble twoChannel twoChannel_rate_pos).prob 0 ∧
    (∑ i : Fin 2, quantumYield twoChannel i) = 1 := by
  constructor
  · exact quantumYield_eq_ensemble_prob twoChannel twoChannel_rate_pos 0
  · exact sum_quantumYield_eq_one_via_kernel twoChannel twoChannel_rate_pos

end QuantumYield
