/-
  Relation artifact — TH-000123 (Boltzmann–Gibbs Statistical Entropy)
  versus TH-000124 (Canonical Partition Function and Thermodynamic Response).

  This module fixes the symbol mapping and the bridge premises that are used by
  `Proofs.lean` and `Statements.lean`.

  Symbol mapping (符号映射):

  * `ι`             : the shared finite microstate index type.  The left theory's
                      probability vectors are indexed by `ι`; the right theory's
                      canonical ensemble is indexed by the same `ι`.
  * `kB`            : Boltzmann's constant.  Both cards write `k_B` and both
                      accepted artifacts carry `0 < k_B` as an explicit
                      hypothesis; the mapping keeps the same real number.
  * `p` (left) ↔ `C.probAt C.beta` (right): the left probability vector is the
                      right canonical (Boltzmann) probability at the ensemble's
                      own inverse temperature `C.beta`.
  * `S_G` (left)   ↔ `C.thermoEntropyAt kB C.beta` (right): the left Gibbs
                      entropy of the mapped probability versus the right
                      thermodynamic entropy `k_B (ln Z + β U)`.
  * `Ω` (left)     ↔ `Fintype.card ι` (right): the number of accessible
                      microstates.

  Bridge premises (桥前提), kept explicit rather than hidden:

  * B1 `sharedStateSpace`  : the same finite microstate type `ι` (with
    `[Fintype ι]` and the right ensemble's `Nonempty ι` witness) is used on both
    sides.
  * B2 `unitDegeneracy`    : the right artifact's `CANON.Ensemble.toKernel`
    bridge sets every degeneracy to `1`, which is exactly the non-degenerate
    `Z = ∑ exp(-β E_i)` written in both cards.
  * B3 `positiveBoltzmann` : the same positive Boltzmann constant `0 < k_B` is
    used on both sides (this is the explicit `hkB`/`hk` hypothesis of both
    artifacts, and the shared `convention` premise gap of both cards).
  * B4 `sameCanonicalProb` : the left probability vector is the right canonical
    distribution at the ensemble's own `β` (formalized by `canonicalProb`).
  * B5 `sameZeroLogConvention` : the `0 log 0 = 0` convention is realized by
    `Real.negMulLog` on the left and by `Real.log 0 = 0` on the right; both give
    the summand `-x log x`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

open scoped BigOperators

namespace ChemRelation

/-! ## Symbol mapping -/

/-- The mapped probability vector: the right canonical (Boltzmann) probability at
the ensemble's own inverse temperature.  This is the object on which the left
Gibbs entropy is evaluated.

    映射后的概率向量：右理论正则系综在自身逆温度处的 Boltzmann 概率；
    左理论 Gibbs 熵即作用在该向量上。-/
noncomputable def canonicalProb {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) : ι → ℝ :=
  C.probAt C.beta

/-- Left-hand entropy functional (Gibbs entropy of the mapped probability). -/
noncomputable def leftEntropy {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (kB : ℝ) : ℝ :=
  Boltz.gibbsEntropy kB (canonicalProb C)

/-- Right-hand entropy functional (thermodynamic entropy at the ensemble's own
inverse temperature). -/
noncomputable def rightEntropy {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (kB : ℝ) : ℝ :=
  C.thermoEntropyAt kB C.beta

/-! ## Bridge premises as predicates

Each bridge premise of the report has a formal counterpart here.  They are not
hidden hypotheses of any theorem: every theorem that needs one names it
explicitly. -/

/-- B1: both sides live on the same finite microstate type.  This is a
typeclass-level premise; the predicate records the right ensemble's nonemptiness
witness, which is what makes `Ω = Fintype.card ι ≥ 1` on the left.

    B1：双方使用同一个有限微观状态类型；这里记录右系综的非空见证，
    它保证左侧的 `Ω = Fintype.card ι ≥ 1`。-/
def sharedStateSpace {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) : Prop :=
  Nonempty ι

theorem sharedStateSpace_of_ensemble {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) :
    sharedStateSpace C := C.nonempty

/-- B2: the unit-degeneracy bridge of the right artifact: every degeneracy of
`C.toKernel` equals `1`, so the right partition function is the card's
`Z = ∑ exp(-β E_i)` without degeneracy factors.

    B2：右工件的单位简并桥；`C.toKernel` 的每个简并度都是 `1`，
    故配分函数即理论卡中无简并因子的 `Z = ∑ exp(-β E_i)`。-/
def unitDegeneracy {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) : Prop :=
  ∀ i : ι, C.toKernel.degeneracy i = 1

theorem unitDegeneracy_holds {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) :
    unitDegeneracy C := fun i => CANON.Ensemble.toKernel_degeneracy C i

/-- B3: the same positive Boltzmann constant is used on both sides.

    B3：双方使用同一个正的 Boltzmann 常数。-/
def positiveBoltzmann (kB : ℝ) : Prop :=
  0 < kB

/-- B4: the left probability vector is the right canonical distribution at the
ensemble's own inverse temperature.

    B4：左侧概率向量就是右侧在系综自身逆温度处的正则分布。-/
def sameCanonicalProb {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (p : ι → ℝ) : Prop :=
  p = C.probAt C.beta

theorem sameCanonicalProb_canonicalProb {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) :
    sameCanonicalProb C (canonicalProb C) := rfl

/-- B5: both sides compute the entropy summand as `-x log x` with the convention
`0 log 0 = 0`; on the left this is `Real.negMulLog`, on the right the plain
`q * Real.log q` with `Real.log 0 = 0`.

    B5：双方都把熵的被加项实现为 `-x log x` 并采用 `0 log 0 = 0` 约定；
    左侧为 `Real.negMulLog`，右侧为 `q * Real.log q` 且 `Real.log 0 = 0`。-/
theorem zeroLogConvention_agrees (x : ℝ) :
    Boltz.entropyTerm x = -(x * Real.log x) := by
  unfold Boltz.entropyTerm Real.negMulLog
  ring

/-- The bundled bridge premise of the relation: the shared finite nonempty state
space, unit degeneracy, the positive Boltzmann constant, the mapped canonical
probability, and the shared `0 log 0 = 0` convention.

    关系的完整桥前提：共享有限非空状态空间、单位简并、正 Boltzmann 常数、
    映射后的正则概率，以及共享的 `0 log 0 = 0` 约定。-/
def bridgePremise {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (kB : ℝ) (p : ι → ℝ) : Prop :=
  sharedStateSpace C ∧ unitDegeneracy C ∧ positiveBoltzmann kB ∧
    sameCanonicalProb C p ∧ (∀ x : ℝ, Boltz.entropyTerm x = -(x * Real.log x))

/-- The canonical mapped pair satisfies the bundled bridge premise, for every
positive Boltzmann constant.

    对每个正 Boltzmann 常数，正则映射对满足该桥前提。-/
theorem bridgePremise_canonical {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) {kB : ℝ}
    (hkB : 0 < kB) : bridgePremise C kB (canonicalProb C) :=
  ⟨sharedStateSpace_of_ensemble C, unitDegeneracy_holds C, hkB,
    sameCanonicalProb_canonicalProb C, zeroLogConvention_agrees⟩

/-! ## The bundling structure used by the main results -/

/-- A fully mapped pair: the same finite microstate type, the same positive
Boltzmann constant, and the left probability vector instantiated as the right
canonical distribution.  This is the candidate-space object of the relation.

    完整映射对：同一有限微观状态类型、同一正 Boltzmann 常数，且左侧概率向量
    取为右侧正则分布。它是本关系的候选空间对象。-/
structure Bridge (ι : Type*) [Fintype ι] where
  ensemble : CANON.Ensemble ι
  kB : ℝ
  kB_pos : 0 < kB

namespace Bridge

variable {ι : Type*} [Fintype ι]

/-- The left entropy of the bridge. -/
noncomputable def leftEntropyOf (B : Bridge ι) : ℝ :=
  leftEntropy B.ensemble B.kB

/-- The right entropy of the bridge. -/
noncomputable def rightEntropyOf (B : Bridge ι) : ℝ :=
  rightEntropy B.ensemble B.kB

/-- The mapped probability vector of the bridge. -/
noncomputable def prob (B : Bridge ι) : ι → ℝ :=
  canonicalProb B.ensemble

end Bridge

end ChemRelation
