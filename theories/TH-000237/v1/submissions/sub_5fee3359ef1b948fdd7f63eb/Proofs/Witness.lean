import Statements
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses and nontriviality checks (TH-000237)

The witnesses instantiate the card's assumptions with a two-point torsional
configuration space and concrete positive model parameters.  The point `1` is
the CT-forming configuration, `D_sol = {0,1}` contains a path to it, while
`D_agg = {0}` is disjoint from `Θ = {1}`.  Numeric barrier heights produce a
strictly smaller CT rate in `D_agg`, and rational rates produce a strict
difference in the LE emission yield.  These checks show that the hypotheses
are jointly satisfiable and that the conclusions are not vacuous.
-/

namespace TICT

open ChemLean.Kernel

noncomputable section

/-! ## Torsional-path witnesses -/

/-- The two-point torsional step relation: the only step is `0 → 1`. -/
def witnessStep (a b : Fin 2) : Prop := a = 0 ∧ b = 1

/-- The CT-forming region consists of the configuration `1`. -/
def witnessTheta : Set (Fin 2) := {1}

/-- The aggregation domain consists of the configuration `0`. -/
def witnessDagg : Set (Fin 2) := {0}

/-- The solution domain contains both configurations. -/
def witnessDsol : Set (Fin 2) := {0, 1}

/-- The accessible-domain record `{0} ⊆ {0,1}`. -/
def witnessDomains : AccessibleDomains (Fin 2) where
  D_agg := witnessDagg
  D_sol := witnessDsol
  subset := by
    intro x hx
    simp [witnessDagg, witnessDsol] at hx ⊢
    exact Or.inl hx

/-- `D_agg` and `Θ` are disjoint in the witness network. -/
theorem witness_disjoint : witnessDagg ∩ witnessTheta = ∅ := by
  ext x
  simp [witnessDagg, witnessTheta]

/-- The witness network satisfies the card's path-exclusion hypothesis. -/
theorem witness_no_path_agg :
    ¬ ReachesCT witnessStep witnessTheta witnessDagg (0 : Fin 2) :=
  no_reachesCT_of_disjoint witness_disjoint 0

/-- Nevertheless, the solution domain does contain a path to the CT region:
the step `0 → 1` stays inside `D_sol`.  Thus the reachability predicate is not
identically false and the aggregation restriction is meaningful. -/
theorem witness_path_sol :
    ReachesCT witnessStep witnessTheta witnessDsol (0 : Fin 2) := by
  refine ⟨1, by simp [witnessTheta], ?_⟩
  refine ⟨by simp [witnessDsol], ?_⟩
  exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl
    (by simp [witnessStep, witnessDsol])

/-- The path `0 → 1` is not a path inside `D_agg`. -/
theorem witness_no_reach_agg :
    ¬ ReachesCT witnessStep witnessTheta witnessDagg (0 : Fin 2) :=
  witness_no_path_agg

/-! ## Arrhenius and yield witnesses -/

/-- A concrete `PhysicalConstants` record with all constants equal to `1`.
This is a satisfiability witness, not a claim about physical CODATA values. -/
def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- The shared pre-exponential factor `A = 1`. -/
def witnessA : ℝ := 1
theorem witnessA_pos : 0 < witnessA := by norm_num [witnessA]

/-- The shared temperature `T = 1`. -/
def witnessT : ℝ := 1
theorem witnessT_pos : 0 < witnessT := by norm_num [witnessT]

/-- A barrier function on the two-point configuration space: `G(D) = 0`
when the solution domain contains configuration `1`, and `G(D) = 1`
otherwise.  Thus `G(D_sol) = 0 < 1 = G(D_agg)`. -/
def witnessBarrier (D : Set (Fin 2)) : ℝ := by
  classical
  exact if (1 : Fin 2) ∈ D then 0 else 1

/-- The witness barrier gap `G(D_sol) < G(D_agg)`. -/
theorem witness_barrier_gap_domains :
    witnessBarrier witnessDomains.D_sol < witnessBarrier witnessDomains.D_agg := by
  classical
  simp [witnessBarrier, witnessDomains, witnessDagg, witnessDsol]

/-- With `A = R = T = 1`, the barrier `G = 1` gives rate `exp(-1)`. -/
theorem witness_k_agg :
    kFromBarrier witnessConstants witnessA witnessA_pos witnessT 1 = Real.exp (-1) := by
  simp [kFromBarrier, barrierInterface, ArrheniusInterface.rateConstant,
    witnessConstants, witnessA, witnessT]

/-- With `A = R = T = 1`, the barrier `G = 0` gives rate `1`. -/
theorem witness_k_sol :
    kFromBarrier witnessConstants witnessA witnessA_pos witnessT 0 = 1 := by
  simp [kFromBarrier, barrierInterface, ArrheniusInterface.rateConstant,
    witnessConstants, witnessA, witnessT]

/-- The strict-rate witness: barrier `1` gives a smaller rate than barrier `0`. -/
theorem witness_barrier_gap :
    kFromBarrier witnessConstants witnessA witnessA_pos witnessT 1 <
      kFromBarrier witnessConstants witnessA witnessA_pos witnessT 0 :=
  kFromBarrier_lt_of_barrier_gt witnessConstants witnessA_pos witnessT_pos
    (by norm_num : (0 : ℝ) < 1)

/-- The domain-level rate comparison on the witness barrier function. -/
theorem witness_rate_gap :
    kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
        witnessDomains.D_agg <
      kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
        witnessDomains.D_sol :=
  kCT_lt_of_barrier_gt witnessConstants witnessA_pos witnessT_pos witnessBarrier
    witness_barrier_gap_domains

/-- A purely rational yield witness: `k_CT = 1` gives `1/2`, while
`k_CT = 1/2` gives `2/3`. -/
theorem witness_yield_gap :
    emissionYield 1 0 1 < emissionYield 1 0 (1 / 2) := by
  norm_num [emissionYield]

/-- The card's main theorem instantiated at the witness network, showing all
path, rate, and yield hypotheses can hold simultaneously and produce strict
conclusions. -/
theorem witness_main_instance :
    NoCTPath witnessStep witnessTheta witnessDomains.D_agg ∧
      kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
          witnessDomains.D_agg <
        kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
          witnessDomains.D_sol ∧
      emissionYield 1 0
          (kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
            witnessDomains.D_sol) <
        emissionYield 1 0
          (kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
            witnessDomains.D_agg) := by
  exact main_predictions witnessDomains witnessStep witnessTheta witness_disjoint
    witnessConstants witnessA_pos witnessT_pos (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 0) witnessBarrier witness_barrier_gap_domains

end

end TICT
