import Definitions

/-!
# NO — statements
-/

namespace NO

open scoped BigOperators
open Module

/-- Squared Hilbert–Schmidt norm is nonnegative. -/
def hsSqNonnegStatement : Prop :=
  ∀ (n : ℕ) (T : CoeffOp n), 0 ≤ hsSq T

/-- `hsSq T = 0` iff `T = 0`. -/
def hsSqEqZeroStatement : Prop :=
  ∀ (n : ℕ) (T : CoeffOp n), hsSq T = 0 ↔ T = 0

/-- Hilbert–Schmidt inner product of `T` with itself is `hsSq T`. -/
def hsInnerSelfStatement : Prop :=
  ∀ (n : ℕ) (T : CoeffOp n), hsInner T T = hsSq T

/-- Squared norm of a difference: Pythagoras expansion. -/
def hsSqSubStatement : Prop :=
  ∀ (n : ℕ) (A B : CoeffOp n), hsSq (A - B) = hsSq A + hsSq B - 2 * hsInner A B

/-- Diagonal operator: Hilbert–Schmidt norm is `∑ᵢ cᵢ²`. -/
def hsSqDiagStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), hsSq (diagOp c) = ∑ i, c i ^ 2

/-- Diagonal operator action on a basis vector: `bᵢ ↦ cᵢ • bᵢ`. -/
def diagOpBasisStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (i : Fin n),
    diagOp c (orbBasis n i) = c i • orbBasis n i

/-- `diagOp c` is self-adjoint. -/
def diagOpAdjointStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), LinearMap.adjoint (diagOp c) = diagOp c

/-- Natural-orbital eigenrelation: the 1-RDM diagonalised by the natural orbitals. -/
def rdmDiagStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (i : Fin n),
    rdmOp (diagOp c) (orbBasis n i) = natOcc c i • orbBasis n i

/-- Natural-orbital occupation numbers are nonnegative. -/
def natOccNonnegStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (i : Fin n), 0 ≤ natOcc c i

/-- Sum of occupation numbers equals `2 ‖C‖²` (trace of `γ` is 2 for a
normalised two-electron state). -/
def natOccSumStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), ∑ i, natOcc c i = 2 * hsSq (diagOp c)

/-- Squared norm of the unnormalised truncation equals `truncNormSq`. -/
def truncNormStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (k : ℕ), hsSq (truncOp k c) = truncNormSq k c

/-- Squared truncation error equals the discarded tail weight. -/
def truncErrorStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (k : ℕ),
    hsSq (diagOp c - truncOp k c) = tailWeightSq k c

/-- Renormalised truncation has unit squared norm. -/
def normalizedNormStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (k : ℕ), 0 < truncNormSq k c →
    hsSq (normalizedTrunc k c) = 1

/-- Overlap `⟨C, Ψ_k⟩ = √(truncNormSq k c)`. -/
def normalizedOverlapStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (k : ℕ), 0 < truncNormSq k c →
    hsInner (diagOp c) (normalizedTrunc k c) = Real.sqrt (truncNormSq k c)

/-- Squared least-squares distance of a normalised state to its renormalised
truncation equals `2 - 2√(truncNormSq k c)`. -/
def normalizedDistanceStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (k : ℕ), 0 < truncNormSq k c →
    hsSq (diagOp c) = 1 →
    hsSq (diagOp c - normalizedTrunc k c) = 2 - 2 * Real.sqrt (truncNormSq k c)

/-- **Eckart–Young / Schmidt lower bound (unnormalised).** Lower minus upper bound: for
any operator `X` of rank at most `k`, the squared Hilbert–Schmidt error of
approximating the diagonal principal expansion by `X` is at least the discarded
tail weight. (The statement is written as `tail ≤ error`.) -/
def optimalUnnormalizedStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), OrderedWeights c → ∀ (k : ℕ) (X : CoeffOp n),
    RankLe X k → tailWeightSq k c ≤ hsSq (diagOp c - X)

/-- **Optimality among unit-norm rank-`k` product approximations.** For a normalised
principal expansion and `0 < truncNormSq k c`, every unit-rank-`k` state `X` has squared
distance at least `2 - 2√(truncNormSq k c)`, with equality at the renormalised truncation. -/
def optimalNormalizedStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), OrderedWeights c → hsSq (diagOp c) = 1 →
    ∀ (k : ℕ), 0 < truncNormSq k c → ∀ (X : CoeffOp n), RankLe X k → hsSq X = 1 →
      2 - 2 * Real.sqrt (truncNormSq k c) ≤ hsSq (diagOp c - X)

/-- The optimal lower bound is attained by the renormalised truncation. -/
def optimalAttainedStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), OrderedWeights c → hsSq (diagOp c) = 1 →
    ∀ (k : ℕ), 0 < truncNormSq k c →
      RankLe (normalizedTrunc k c) k ∧
      hsSq (diagOp c - normalizedTrunc k c) = 2 - 2 * Real.sqrt (truncNormSq k c)

/-- Exact recovery once the truncation rank reaches the Schmidt rank of the
diagonal expansion. -/
def exactRecoveryStatement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), OrderedWeights c → ∀ (k : ℕ),
    Module.finrank ℝ (LinearMap.range (diagOp c)) ≤ k → truncOp k c = diagOp c

/-- Composite result. -/
def ResultStatement : Prop :=
  hsSqNonnegStatement ∧ hsSqEqZeroStatement ∧ hsInnerSelfStatement ∧
  hsSqSubStatement ∧ hsSqDiagStatement ∧ diagOpBasisStatement ∧ diagOpAdjointStatement ∧
  rdmDiagStatement ∧ natOccNonnegStatement ∧ natOccSumStatement ∧
  truncNormStatement ∧ truncErrorStatement ∧ normalizedNormStatement ∧
  normalizedOverlapStatement ∧ normalizedDistanceStatement ∧
  optimalUnnormalizedStatement ∧ optimalNormalizedStatement ∧ optimalAttainedStatement ∧
  exactRecoveryStatement

/-- Non-empty concrete witness with `n = 2`, `c = (4/5, 3/5)`, `k = 1`. -/
def witnessStatement : Prop :=
  OrderedWeights witnessC ∧
  hsSq (diagOp witnessC) = 1 ∧
  truncNormSq 1 witnessC = 16 / 25 ∧
  tailWeightSq 1 witnessC = 9 / 25 ∧
  hsSq (diagOp witnessC - truncOp 1 witnessC) = 9 / 25 ∧
  hsSq (normalizedTrunc 1 witnessC) = 1 ∧
  hsSq (diagOp witnessC - normalizedTrunc 1 witnessC) = 2 / 5

end NO
