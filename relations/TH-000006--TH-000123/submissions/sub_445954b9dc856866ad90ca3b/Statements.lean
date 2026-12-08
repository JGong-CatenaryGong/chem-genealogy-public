/-
  ChemRelation — statements and primary result for the relation between
  TH-000006 Jarzynski Equality and TH-000123 Boltzmann–Gibbs Statistical Entropy.

  Main result / 主结果:
  `ChemRelation.Result` composes the right theory's canonical Gibbs-entropy
  identity with the left theory's Jarzynski equality.  At the explicit bridge
  `β = 1`, `T = 1/k_B`, `F = -(1/β) log Z`, it proves:
  * `S_G(initial) = k_B (log Z_i + U_i)` and the same for the final ensemble;
  * `ΔF = ΔU - T ΔS_G` (free-energy/entropy decomposition);
  * `exp(-ΔF) = <exp(-W)>` (the accepted left Jarzynski equality);
  * `exp(-(ΔU - T ΔS_G)) = <exp(-W)>` (the composed form);
  * `ΔF ≤ <W>` (the second law) and positivity of the two witness averages.

  Boundary / 边界:
  `ChemRelation.initial_entropy_lt_boltzmann` and
  `ChemRelation.initial_entropy_lt_log_two` show that the right maximum-entropy
  bound is strict on the left initial canonical state, because that state is
  not uniform (`ChemRelation.initial_ne_uniform`).  This is the concrete
  distinguishability point: the right entropy is label-invariant and blind to
  the canonical energy label, while the left Jarzynski average uses the fixed
  work labeling.

  Non-empty witness / 非空见证:
  `ChemRelation.witness : ResultStatement 1` instantiates the main result at
  `k_B = 1`; `ChemRelation.concrete_values` records the explicit work values
  and the second-law inequality.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

open ChemLean.Kernel

/-- The proposition proved by the primary relation declaration.

主关系声明所证明的命题。 -/
def ResultStatement (kB : ℝ) : Prop :=
    Boltz.gibbsEntropy kB Jarzynski.initial.prob =
        kB * (Real.log Jarzynski.initial.partitionFunction +
          internalEnergy Jarzynski.initial) ∧
    Boltz.gibbsEntropy kB Jarzynski.final.prob =
        kB * (Real.log Jarzynski.final.partitionFunction +
          internalEnergy Jarzynski.final) ∧
    Jarzynski.deltaF =
      (internalEnergy Jarzynski.final - internalEnergy Jarzynski.initial) -
        (1 / kB) * (Boltz.gibbsEntropy kB Jarzynski.final.prob -
          Boltz.gibbsEntropy kB Jarzynski.initial.prob) ∧
    Real.exp (-Jarzynski.deltaF) = Jarzynski.expWork ∧
    Real.exp (-((internalEnergy Jarzynski.final - internalEnergy Jarzynski.initial) -
        (1 / kB) * (Boltz.gibbsEntropy kB Jarzynski.final.prob -
          Boltz.gibbsEntropy kB Jarzynski.initial.prob))) = Jarzynski.expWork ∧
    Jarzynski.deltaF ≤ meanWork ∧
    0 < Jarzynski.expWork ∧ 0 < meanWork

/-- **Main result**: the right Gibbs entropy of the left endpoint canonical
ensembles satisfies the canonical identity `S_G = k_B (log Z + βU)`, and the
left Jarzynski free-energy difference decomposes as `ΔF = ΔU - T ΔS_G`.
The exponential form `exp(-(ΔU - T ΔS_G)) = <exp(-W)>` and the second law
`ΔF ≤ <W>` are the composed consequences.

**主结果**：右端 Gibbs 熵在左端两端正则系综上满足正则恒等式
`S_G = k_B (log Z + βU)`，左端 Jarzynski 自由能差分解为 `ΔF = ΔU - T ΔS_G`；
指数形式 `exp(-(ΔU - T ΔS_G)) = <exp(-W)>` 与第二定律 `ΔF ≤ <W>` 是组合推论。 -/
theorem Result {kB : ℝ} (B : CanonicalBridge kB) : ResultStatement kB := by
  have hSi := gibbsEntropy_canonical kB Jarzynski.initial B.initial_degeneracy
  have hSf := gibbsEntropy_canonical kB Jarzynski.final B.final_degeneracy
  have hmain : Real.exp (-Jarzynski.deltaF) = Jarzynski.expWork := by
    simpa [Jarzynski.initial, Jarzynski.ensemble] using
      (Jarzynski.two_state_equality).1
  have hcomp := deltaF_eq_internalEnergy_sub_temperature_entropy kB B.hkB
  refine ⟨?_, ?_, hcomp, hmain, ?_, second_law, expWork_pos, meanWork_pos⟩
  · simpa [internalEnergy, B.initial_beta] using hSi
  · simpa [internalEnergy, B.final_beta] using hSf
  · rw [← hcomp]
    exact hmain

/-- **Non-empty concrete witness**: the main result at `k_B = 1`.

**非空具体见证**：主结果在 `k_B = 1` 处的实例。 -/
theorem witness : ResultStatement (1 : ℝ) :=
  Result (canonicalBridge 1 (by norm_num))

/-- The explicit work values and the second-law inequality for the left
two-state instance.

左端二态实例的显式功值与第二定律不等式。 -/
theorem concrete_values :
    Jarzynski.expWork = (1 + Real.exp (-2)) / (1 + Real.exp (-1)) ∧
    meanWork = (2 - Real.exp (-1)) / (1 + Real.exp (-1)) ∧
    Jarzynski.deltaF ≤ meanWork :=
  ⟨expWork_value, meanWork_value, second_law⟩

/-- Boundary: the right maximum-entropy bound is strict at the left initial
canonical state.

边界：右端最大熵界在左端初始正则态上严格成立。 -/
theorem initial_entropy_lt_boltzmann_boundary (kB : ℝ) (hkB : 0 < kB) :
    Boltz.gibbsEntropy kB Jarzynski.initial.prob <
      Boltz.boltzmannEntropy kB (Fintype.card Bool) :=
  initial_entropy_lt_boltzmann kB hkB

/-- Boundary in the concrete `Ω = 2` form: `S_G(initial) < k_B log 2`.

`Ω = 2` 的具体边界形式：`S_G(initial) < k_B log 2`。 -/
theorem initial_entropy_lt_log_two (kB : ℝ) (hkB : 0 < kB) :
    Boltz.gibbsEntropy kB Jarzynski.initial.prob < kB * Real.log 2 := by
  have h := initial_entropy_lt_boltzmann kB hkB
  simpa [Boltz.boltzmannEntropy] using h

/-- Boundary: the left initial canonical distribution is not the uniform
microcanonical distribution, so the right uniqueness clause has substantive
content on the left model.

边界：左端初始正则分布不是均匀微正则分布，因此右端唯一性条款在左端模型上
具有实质内容。 -/
theorem initial_ne_uniform_boundary :
    Jarzynski.initial.prob ≠ Boltz.uniformDist Bool :=
  initial_ne_uniform

end ChemRelation

namespace ChemRelation

open ChemLean.Kernel

/-- Boundary/distinguishability: the right Gibbs entropy is invariant under
swapping the two microstate labels, while the left exponential work average
(with its fixed work labeling) strictly detects the swap.  Thus the two
theories are not observationally equivalent on the labeled microstate
interface; the composition `Result` uses the aligned labeling.

边界/可区分性：右端 Gibbs 熵在互换两个微观态标签下不变，而左端指数功平均
（保持固定功标签）会检测到该互换。因此两理论在带标签微观态接口上并非观察
等价；组合结果 `Result` 使用的是对齐后的标签。 -/
theorem label_swap_distinguishes (kB : ℝ) :
    Boltz.gibbsEntropy kB (fun i => Jarzynski.initial.prob (Equiv.swap false true i)) =
        Boltz.gibbsEntropy kB Jarzynski.initial.prob ∧
      expWorkOf (fun i => Jarzynski.initial.prob (Equiv.swap false true i)) ≠
        expWorkOf Jarzynski.initial.prob ∧
      expWorkOf Jarzynski.initial.prob = Jarzynski.expWork :=
  ⟨gibbsEntropy_swap kB Jarzynski.initial.prob, expWorkOf_swap_ne, expWorkOf_initial⟩

end ChemRelation
