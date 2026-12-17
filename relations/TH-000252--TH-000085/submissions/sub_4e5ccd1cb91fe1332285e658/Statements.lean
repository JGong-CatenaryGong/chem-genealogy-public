/-
  Statements, non-empty concrete witnesses and compatibility boundary lemmas
  for the relation between TH-000252 (Aggregation Structure to
  Accessible-Configuration Confinement) and TH-000085 (Molecular-Mechanics
  Force Field).

  TH-000252 与 TH-000085 关系的声明、非空具体见证与相容性边界引理。
-/
import Proofs

set_option linter.unusedVariables false

noncomputable section

namespace ChemRelation

/-- **Primary relation declaration.**  Conditional composition between the
left TH-000252 monotonicity theory (Aggregation Structure to
Accessible-Configuration Confinement) and the right TH-000085 molecular-mechanics
force field, under the explicit bridge premise `ChemRelation.bridgePremise`
(solution confinement `U_sol = 0`, aggregate confinement `U_agg ≥ 0`) with the
left base potential instantiated as the right steric energy
`ChemRelation.mmPotential ff = MM.stericEnergy ff` on `Q = MM.Pos ι`.

**主关系声明。** 在显式桥前提 `ChemRelation.bridgePremise`（溶液约束
`U_sol = 0`、聚集约束 `U_agg ≥ 0`）下，把左工件基础势实例化为右工位阻能
`ChemRelation.mmPotential ff = MM.stericEnergy ff`（定义域 `Q = MM.Pos ι`），
得到 TH-000252 聚集构型约束理论与 TH-000085 分子力学力场的条件组合。 -/
theorem Result {ι : Type*} [DecidableEq ι]
    (ff : MM.ForceField ι) (x : MM.Pos ι)
    (hm : IsTermwiseMinimized ff x) (hd : SliceDifferentiable ff x)
    (U_sol U_agg : ChemLean.AIES.Potential (MM.Pos ι))
    (hbridge : bridgePremise U_sol U_agg)
    (C : Set (MM.Pos ι)) (E F_R : ℝ) :
    ResultStatement ff U_sol U_agg x C E F_R :=
  result ff x hm hd U_sol U_agg hbridge C E F_R

namespace Witness

/-- The concrete two-atom force field `MM.Examples.ff2` and its reference
geometry `MM.Examples.x2` satisfy all termwise minimization hypotheses: the
unique bond is at `r₀ = 1`, the angle and torsion sets are empty, the unique
allowed nonbonded pair `(0, 1)` sits at its Lennard-Jones well `−1`, and both
charges are zero (like-signed).

具体双原子力场 `MM.Examples.ff2` 与其参考几何 `MM.Examples.x2` 满足全部逐项
极小假设：唯一一根键处于 `r₀ = 1`，键角与扭转集合为空，唯一允许非键对
`(0, 1)` 处于 LJ 井底 `−1`，两个电荷均为零（同号）。 -/
theorem witness_termwise :
    IsTermwiseMinimized MM.Examples.ff2 MM.Examples.x2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_singleton.mp hb with rfl
    rw [MM.Examples.x2_dist]
    rfl
  · intro a ha
    exact absurd ha (Finset.notMem_empty a)
  · intro t ht
    exact absurd ht (Finset.notMem_empty t)
  · intro p hp
    rcases Finset.mem_singleton.mp hp with rfl
    exact MM.Examples.twoAtom_pairEnergy
  · intro p hp
    rcases Finset.mem_singleton.mp hp with rfl
    simp only [MM.Examples.ff2]
    norm_num

/-- The witness bridge: zero solution confinement and the nonnegative bond
energy of `MM.Examples.ff2` as aggregate confinement.

见证桥：零溶液约束与 `MM.Examples.ff2` 的非负键能作为聚集约束。 -/
theorem witness_bridge :
    bridgePremise (zeroPotential (ι := Fin 2))
      (MM.bondEnergy MM.Examples.ff2) :=
  bondEnergy_bridgePremise MM.Examples.ff2

/-- At the two-atom witness geometry the bond energy vanishes (the bond sits at
its reference length `r₀ = 1`).

在双原子见证几何处键能为零（键处于参考键长 `r₀ = 1`）。 -/
theorem witness_bondEnergy_x2 :
    MM.bondEnergy MM.Examples.ff2 MM.Examples.x2 = 0 := by
  simp only [MM.bondEnergy, MM.bondTerm, MM.Examples.ff2,
    Finset.sum_singleton, MM.Examples.x2_dist]
  norm_num

/-- Non-empty concrete witness: the primary relation instantiated at
`ff = MM.Examples.ff2`, `x = MM.Examples.x2`, `U_sol = zeroPotential`,
`U_agg = MM.bondEnergy ff2`, `C = Set.univ`, `E = 1/2`, `F_R = 0`.

非空具体见证：把主关系在 `ff = MM.Examples.ff2`、`x = MM.Examples.x2`、
`U_sol = zeroPotential`、`U_agg = MM.bondEnergy ff2`、`C = Set.univ`、
`E = 1/2`、`F_R = 0` 上实例化。 -/
theorem witness_Result :
    ResultStatement MM.Examples.ff2 (zeroPotential (ι := Fin 2))
      (MM.bondEnergy MM.Examples.ff2) MM.Examples.x2 Set.univ (1 / 2) 0 :=
  Result MM.Examples.ff2 MM.Examples.x2 witness_termwise
    (fun i c => MM.Examples.twoAtom_differentiable i c)
    (zeroPotential (ι := Fin 2)) (MM.bondEnergy MM.Examples.ff2)
    witness_bridge Set.univ (1 / 2) 0

/-- Explicit numerical non-triviality checks at the witness point: the steric
energy is `−1`, the bond confinement potential vanishes at `x2`, the solution
effective potential at `x2` is `−1`, and `x2` lies in both accessible domains
at cutoff `E = 1/2` (since `−1 ≤ 1/2`).

见证点处的显式数值非平凡性检验：位阻能为 `−1`，键约束势在 `x2` 处为零，
溶液有效势在 `x2` 处为 `−1`，且 `x2` 在截断 `E = 1/2` 下同时属于两个可达域
（因 `−1 ≤ 1/2`）。 -/
theorem witness_values :
    MM.stericEnergy MM.Examples.ff2 MM.Examples.x2 = -1 ∧
    MM.bondEnergy MM.Examples.ff2 MM.Examples.x2 = 0 ∧
    ChemLean.AIES.effectivePotential (mmPotential MM.Examples.ff2)
        (zeroPotential (ι := Fin 2)) MM.Examples.x2 = -1 ∧
    MM.Examples.x2 ∈ ChemLean.AIES.accessibleDomain
        (mmPotential MM.Examples.ff2) (zeroPotential (ι := Fin 2)) (1 / 2) ∧
    MM.Examples.x2 ∈ ChemLean.AIES.accessibleDomain
        (mmPotential MM.Examples.ff2)
        (MM.bondEnergy MM.Examples.ff2) (1 / 2) := by
  refine ⟨MM.Examples.twoAtom_stericEnergy, witness_bondEnergy_x2, ?_, ?_, ?_⟩
  · simp [ChemLean.AIES.effectivePotential, mmPotential, zeroPotential,
      MM.Examples.twoAtom_stericEnergy]
  · simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential,
      zeroPotential, add_zero, MM.Examples.twoAtom_stericEnergy]
    norm_num
  · simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential,
      MM.Examples.twoAtom_stericEnergy, witness_bondEnergy_x2, add_zero]
    norm_num

/-- At the witness point `x2` the bridge makes `U_sol(x2) = U_agg(x2) = 0`,
`x2` is a global minimizer of `V` (`MM.Examples.twoAtom_isGlobalMin`), and
`C = Set.univ`, `E = 1/2`, `F_R = 0` satisfy the finiteness conditions.  The
composition then pins both barriers to the minimized steric energy `−1`; this
equals the solution barrier, confirming the proved inequality is non-trivial.

在见证点 `x2` 处，桥使 `U_sol(x2) = U_agg(x2) = 0`，`x2` 是 `V` 的全局极小点
（`MM.Examples.twoAtom_isGlobalMin`），且 `C = Set.univ`、`E = 1/2`、
`F_R = 0` 满足有限性条件。组合把两个势垒都钉在极小位阻能 `−1`，与溶液势垒
相等，确认所证不等式非平凡。 -/
theorem witness_barriers :
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential MM.Examples.ff2)
          (zeroPotential (ι := Fin 2))) 0
        (ChemLean.AIES.accessibleDomain (mmPotential MM.Examples.ff2)
          (zeroPotential (ι := Fin 2)) (1 / 2)) Set.univ =
      ((-1 : ℝ) : WithTop ℝ) ∧
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential (mmPotential MM.Examples.ff2)
          (MM.bondEnergy MM.Examples.ff2)) 0
        (ChemLean.AIES.accessibleDomain (mmPotential MM.Examples.ff2)
          (MM.bondEnergy MM.Examples.ff2) (1 / 2)) Set.univ =
      ((-1 : ℝ) : WithTop ℝ) := by
  have h := mm_globalMin_composition MM.Examples.ff2
    (zeroPotential (ι := Fin 2)) (MM.bondEnergy MM.Examples.ff2)
    witness_bridge MM.Examples.x2 Set.univ (1 / 2) 0
    MM.Examples.twoAtom_isGlobalMin (by trivial)
    (by rfl) witness_bondEnergy_x2 (by
      rw [MM.Examples.twoAtom_stericEnergy]
      norm_num)
  have hsol := h.2.2.2.2.1
  have hagg := h.2.2.2.2.2
  constructor
  · simpa [MM.Examples.twoAtom_stericEnergy] using hsol
  · simpa [MM.Examples.twoAtom_stericEnergy] using hagg

/-- Boundary witness: when the bridge premise fails, the composition fails.
Take the constant negative aggregate potential `U_agg = -1` on `MM.Pos (Fin 2)`:
then `bridgePremise zeroPotential witnessUNeg` is false, the pointwise
effective-potential order at `x2` is reversed (`−1 > −2`), and at cutoff
`E = -3/2` the aggregate domain contains `x2` (`−2 ≤ −3/2`) while the solution
domain does not (`−1 > −3/2`), so domain inclusion fails.  Thus the
nonnegativity/zero-confinement bridge premise is a genuine extra hypothesis.

边界见证：桥前提失效时组合失败。取 `MM.Pos (Fin 2)` 上常数负聚集势
`U_agg = -1`：则 `bridgePremise zeroPotential witnessUNeg` 为假，`x2` 处逐点
有效势排序反转（`−1 > −2`），并在截断 `E = -3/2` 下聚集域包含 `x2`
（`−2 ≤ −3/2`）而溶液域不包含 `x2`（`−1 > −3/2`），故域包含失效。因此
零溶液/非负聚集的桥前提是真正的额外假设。 -/
def witnessUNeg : ChemLean.AIES.Potential (MM.Pos (Fin 2)) := fun _ => -1

theorem boundary_bridge_fails :
    ¬ bridgePremise (zeroPotential (ι := Fin 2)) witnessUNeg ∧
    ¬ (ChemLean.AIES.effectivePotential (mmPotential MM.Examples.ff2)
          (zeroPotential (ι := Fin 2)) MM.Examples.x2 ≤
        ChemLean.AIES.effectivePotential (mmPotential MM.Examples.ff2)
          witnessUNeg MM.Examples.x2) ∧
    MM.Examples.x2 ∈ ChemLean.AIES.accessibleDomain
        (mmPotential MM.Examples.ff2) witnessUNeg (-3 / 2) ∧
    MM.Examples.x2 ∉ ChemLean.AIES.accessibleDomain
        (mmPotential MM.Examples.ff2) (zeroPotential (ι := Fin 2)) (-3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hle := h.2 MM.Examples.x2
    have hval : witnessUNeg MM.Examples.x2 = -1 := rfl
    linarith
  · simp only [ChemLean.AIES.effectivePotential, mmPotential,
      zeroPotential, witnessUNeg, MM.Examples.twoAtom_stericEnergy]
    norm_num
  · simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential,
      witnessUNeg, MM.Examples.twoAtom_stericEnergy]
    norm_num
  · intro hmem
    simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential,
      zeroPotential, MM.Examples.twoAtom_stericEnergy] at hmem
    norm_num at hmem

/-! ## Strict domain inclusion witness -/

/-- The stretched two-atom configuration at distance `2`: atom 0 at the
origin, atom 1 at `(2, 0, 0)`.

距离为 `2` 的拉伸双原子构型：原子 0 位于原点，原子 1 位于 `(2, 0, 0)`。 -/
def y2 : MM.Pos (Fin 2) := fun i => if i = 0 then MM.vec3 0 0 0 else MM.vec3 2 0 0

@[simp] theorem y2_0 : y2 0 = MM.vec3 0 0 0 := by simp [y2]
@[simp] theorem y2_1 : y2 1 = MM.vec3 2 0 0 := by simp [y2]

/-- The stretched witness has interatomic distance `2`. -/
theorem y2_dist : dist (y2 0) (y2 1) = 2 := by
  rw [y2_0, y2_1, MM.dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Steric energy of the stretched configuration:
`V(y2) = 1/2 * (2-1)^2 + 1/2^12 - 2/2^6 = 1921/4096`.

拉伸构型的位阻能：`V(y2) = 1/2 * (2-1)^2 + 1/2^12 - 2/2^6 = 1921/4096`。 -/
theorem y2_steric :
    MM.stericEnergy MM.Examples.ff2 y2 = 1921 / 4096 := by
  simp only [MM.stericEnergy, MM.bondEnergy, MM.angleEnergy, MM.torsionEnergy,
    MM.nonbondedEnergy, MM.Examples.ff2, Finset.sum_empty, Finset.sum_singleton,
    MM.bondTerm, MM.nonbondedPairEnergy, MM.ljPairEnergy, MM.coulombPairEnergy,
    y2_dist]
  norm_num

/-- Bond energy of the stretched configuration:
`U_agg(y2) = MM.bondEnergy ff2 y2 = 1/2`.

拉伸构型的键约束势：`U_agg(y2) = MM.bondEnergy ff2 y2 = 1/2`。 -/
theorem y2_bond :
    MM.bondEnergy MM.Examples.ff2 y2 = 1 / 2 := by
  simp only [MM.bondEnergy, MM.Examples.ff2, Finset.sum_singleton,
    MM.bondTerm, y2_dist]
  norm_num

/-- Strict domain inclusion witness: at cutoff `E = 1/2` with
`U_agg = MM.bondEnergy ff2`, the stretched configuration `y2` satisfies
`V(y2) = 1921/4096 ≤ 1/2` (so `y2 ∈ D_sol(1/2)`) but
`V(y2) + U_agg(y2) = 3969/4096 > 1/2` (so `y2 ∉ D_agg(1/2)`).  Hence the
proved inclusion `D_agg(1/2) ⊆ D_sol(1/2)` is strict; nevertheless
`ChemRelation.Witness.witness_barriers` shows both barriers equal `−1`.

严格域包含见证：在截断 `E = 1/2` 与 `U_agg = MM.bondEnergy ff2` 下，拉伸构型
`y2` 满足 `V(y2) = 1921/4096 ≤ 1/2`（故 `y2 ∈ D_sol(1/2)`），但
`V(y2) + U_agg(y2) = 3969/4096 > 1/2`（故 `y2 ∉ D_agg(1/2)`）。因此已证包含
`D_agg(1/2) ⊆ D_sol(1/2)` 是严格的；而
`ChemRelation.Witness.witness_barriers` 表明两个势垒都等于 `−1`。 -/
theorem witness_strict_domain :
    y2 ∈ ChemLean.AIES.accessibleDomain (mmPotential MM.Examples.ff2)
        (zeroPotential (ι := Fin 2)) (1 / 2) ∧
    y2 ∉ ChemLean.AIES.accessibleDomain (mmPotential MM.Examples.ff2)
        (MM.bondEnergy MM.Examples.ff2) (1 / 2) := by
  constructor
  · simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential,
      zeroPotential, add_zero, y2_steric]
    norm_num
  · intro hmem
    simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      Set.mem_ofPred_eq, ChemLean.AIES.effectivePotential, mmPotential,
      y2_steric, y2_bond] at hmem
    norm_num at hmem

end Witness

end ChemRelation
