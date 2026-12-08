/-
  ChemRelation — root module of the relation artifact.

  Relation: TH-000006 Jarzynski Equality (Jarzynski 等式)
        ↔  TH-000123 Boltzmann–Gibbs Statistical Entropy (Boltzmann–Gibbs 统计熵).

  Relation kind: `conditionalComposition`.

  Status: `proved` (mathematical composition under the explicit canonical
  bridge `ChemRelation.CanonicalBridge`; the additional thermodynamic reading
  of `S_G` as measured entropy is recorded as a conditional premise gap, not
  asserted as a theorem).

  What is established / 建立的内容:
  * `ChemRelation.Result`: for every positive `k_B` and every discharged
    canonical bridge, the right Gibbs entropy of the left endpoint canonical
    ensembles satisfies `S_G = k_B (log Z + βU)`; the left Jarzynski
    free-energy difference satisfies `ΔF = ΔU - T ΔS_G`; and
    `exp(-(ΔU - T ΔS_G)) = <exp(-W)>`.
  * `ChemRelation.concrete_values`: on the left two-state instance,
    `<exp(-W)> = (1+e^{-2})/(1+e^{-1})`, `<W> = (2-e^{-1})/(1+e^{-1})`,
    and the second law `ΔF ≤ <W>` holds.
  * `ChemRelation.witness`: a non-empty concrete instantiation at `k_B = 1`.
  * `ChemRelation.initial_entropy_lt_log_two`: right-theory boundary result;
    the maximum-entropy bound is strict on the left initial canonical state
    because that state is not uniform.
  * `ChemRelation.label_swap_distinguishes`: the right Gibbs entropy is
    invariant under swapping the two microstate labels, while the left
    exponential work average (fixed work labels) detects the swap; this is the
    concrete distinguishability boundary.

  What is NOT claimed / 未声称:
  * no continuum-time or quantum Jarzynski equality;
  * no derivation of the left ensemble from the right entropy principle;
  * no assertion that the right `S_G` equals a measured thermodynamic entropy
    (right card's own non-claim; this is bridge premise B2, conditional);
  * no claim that the two theories are observationally equivalent: the right
    entropy is label-invariant, while the left work average uses the fixed
    energy/work labeling; `initial_ne_uniform_boundary` records the concrete
    boundary.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of TH-000006 v3
    (sub_a3c823adb1f8608468502ca4, commit d8f858cecc4e76a18c14bcd37dec4ddd8778c577);
  * `Proofs.RightInterface` — source-annotated interface copy of TH-000123 v3
    (sub_f0d5d712475f76165e1a039c, commit 80c1499364dacf4f13efe8df2165a46027fbe992);
  * `Definitions` — symbol mapping, canonical bridge data, `internalEnergy`,
    `temperature`, `freeEnergy`, `meanWork`;
  * `Proofs` — canonical entropy identity, free-energy identity, composition,
    Jensen second law, concrete values, boundary lemmas;
  * `Statements` — `ResultStatement`, primary declaration `Result`, concrete
    witness, boundary statements.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

namespace ChemRelation

end ChemRelation

/-! Axiom audit of the primary relation declaration and its supporting
theorems.  The expected output contains only `propext`, `Classical.choice`
and `Quot.sound` (or no axioms). -/
#print axioms ChemRelation.Result
#print axioms ChemRelation.witness
#print axioms ChemRelation.concrete_values
#print axioms ChemRelation.canonicalBridge
#print axioms ChemRelation.deltaF_eq_internalEnergy_sub_temperature_entropy
#print axioms ChemRelation.second_law
#print axioms ChemRelation.initial_entropy_lt_log_two
#print axioms ChemRelation.initial_ne_uniform_boundary
#print axioms ChemRelation.label_swap_distinguishes
