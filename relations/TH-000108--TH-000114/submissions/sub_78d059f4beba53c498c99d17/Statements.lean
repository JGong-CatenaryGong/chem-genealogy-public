/-
  ChemRelation — main comparison statement between

  * TH-000108 v3 "Legendre Transformation of Thermodynamic Potentials"
    (热力学势的 Legendre 变换), card-level result
    `Legendre.Process.hasDerivAt_G`:
    $dG=-S\,dT+V\,dp+\sum_i\mu_i\,dn_i$, and
  * TH-000114 v3 "Gibbs Phase Rule" (Gibbs 相律), card-level result
    `GibbsPhaseRule.gibbs_phase_rule`: $F=C-P+2$ from the integer
    constraint balance, with the chemical-potential equality supplying
    $C(P-1)$ independent constraints (`chemicalConstraints_eq`),

  under the explicit `ChemRelation.PhaseBridge`.

  ## What is and is not claimed

  The two accepted artifacts model different objects: the left one is a
  differentiable thermodynamic process and its Legendre potentials; the right
  one is a pure integer counting model of multiphase equilibrium.  Neither
  artifact contains the other.  What *is* proved here is a conditional
  composition:

  * the right-hand phase rule and fixed-`T,p` count are used unchanged
    (`gibbs_phase_rule`, `fixed_temperature_pressure`);
  * the right-hand chemical-constraint count $C(P-1)$ is identified with the
    number of component-phase comparison directions in the bridge
    (`chemicalConstraints_eq` plus `components_eq`, `card_phases`);
  * at fixed temperature and pressure, the accepted left-hand Gibbs
    differential reduces to $\sum_i\mu_i\,dn_i$, so the derivative of the
    total Gibbs energy of the phase family under a component-conserving
    transfer is $\sum_a\sum_i\mu_{a,i}\,\xi_{a,i}$
    (`totalG_hasDerivAt`);
  * this derivative vanishes for every conserving transfer if and only if
    every species has the same chemical potential in all phases
    (`conserved_stationary_iff_mu_eq`, `chemical_stationary_iff`).

  The composition therefore supplies the thermodynamic content of the
  right-hand counting premise: the $C(P-1)$ chemical constraints counted by
  the phase rule are exactly the first-order equilibrium conditions of the
  left-hand total Gibbs energy.  It does **not** derive the phase rule from
  the Legendre formalism, does not identify the two models, and does not
  assert a physical equivalence of the two cards beyond the explicit bridge.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

open scoped BigOperators

/-- **Main declaration `ChemRelation.Result`.**  For every right-hand
nonreacting equilibrium counting model `M`, every component count `m`, every
finite phase index type `ι`, every explicit bridge `B : PhaseBridge M m ι`, and
every admissibility condition `M.phases ≤ M.components`:

(1) the bridge aligns `M.components` with `m`;
(2) the right-hand phase rule holds: $F=C-P+2$;
(3) the right-hand fixed-`T,p` count holds: $F'=C-P$;
(4) the right-hand chemical-constraint count is $C(P-1)$;
(5) along a transfer with `T'=0`, `p'=0` and `n'=ξ`, the total Gibbs energy
    has derivative $\sum_a\sum_i\mu_{a,i}\xi_{a,i}$;
(6) for any weights, the weighted sum over every conserving transfer vanishes
    if and only if the weights are independent of the phase;
(7) for the bridge's actual chemical potentials, the total Gibbs energy is
    stationary under every conserving transfer if and only if every species
    has the same chemical potential in all phases.

All bridge premises are explicit fields of `B`; no field asserts the phase
rule or identifies the two models. -/
theorem Result (M : GibbsPhaseRule.NonReactingEquilibrium) (m : ℕ) (ι : Type*)
    [Fintype ι] (B : PhaseBridge M m ι) (_hPC : M.phases ≤ M.components) :
    (M.components = m) ∧
      (M.degreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ) + 2) ∧
      (M.fixedTpDegreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ)) ∧
      (M.chemicalConstraints = (M.components : ℤ) * ((M.phases : ℤ) - 1)) ∧
      (∀ (ξ : ι → Fin m → ℝ) (_hξ : ConservedTransfer ξ)
          (_hT : ∀ a, (B.phase a).T' B.t = 0)
          (_hp : ∀ a, (B.phase a).p' B.t = 0)
          (_hn : ∀ a i, (B.phase a).n' i B.t = ξ a i),
        HasDerivAt B.totalG (∑ a, ∑ i, (B.phase a).μ i B.t * ξ a i) B.t) ∧
      (∀ μs : ι → Fin m → ℝ,
        ((∀ ξ : ι → Fin m → ℝ, ConservedTransfer ξ →
            ∑ a, ∑ i, μs a i * ξ a i = 0) ↔
          (∀ a b i, μs a i = μs b i))) ∧
      ((∀ ξ : ι → Fin m → ℝ, ConservedTransfer ξ →
          ∑ a, ∑ i, (B.phase a).μ i B.t * ξ a i = 0) ↔
        (∀ a b i, (B.phase a).μ i B.t = (B.phase b).μ i B.t)) := by
  classical
  refine ⟨B.components_eq, GibbsPhaseRule.gibbs_phase_rule M,
    GibbsPhaseRule.fixed_temperature_pressure M _hPC, M.chemicalConstraints_eq,
    ?_, ?_, ?_⟩
  · intro ξ _ hT hp hn
    exact totalG_hasDerivAt B ξ hT hp hn
  · intro μs
    exact conserved_stationary_iff_mu_eq B.nonempty.some μs
  · exact chemical_stationary_iff B.nonempty.some B

/-- The composed equilibrium characterization in a single iff: for the bridge
chemical potentials, the right-hand chemical-potential equality premise is
equivalent to stationarity of the left-hand total Gibbs energy under all
component-conserving transfers. -/
theorem chemical_equilibrium_composition
    (M : GibbsPhaseRule.NonReactingEquilibrium) (m : ℕ) (ι : Type*)
    [Fintype ι] (B : PhaseBridge M m ι) :
    ((∀ ξ : ι → Fin m → ℝ, ConservedTransfer ξ →
        ∑ a, ∑ i, (B.phase a).μ i B.t * ξ a i = 0) ↔
      (∀ a b i, (B.phase a).μ i B.t = (B.phase b).μ i B.t)) := by
  classical
  exact chemical_stationary_iff B.nonempty.some B

/-- **Reference-phase form of the composition.**  Choosing a reference phase
`a0`, the right-hand chemical-potential equality premise is equivalent to the
family of equalities $\mu_{a,i}=\mu_{a_0,i}$: one condition for each
non-reference phase and each species, i.e. the $C(P-1)$ constraints counted
by `GibbsPhaseRule.NonReactingEquilibrium.chemicalConstraints_eq`. -/
theorem chemical_constraints_reference
    (M : GibbsPhaseRule.NonReactingEquilibrium) (m : ℕ) (ι : Type*)
    [Fintype ι] (B : PhaseBridge M m ι) (a0 : ι) :
    ((∀ ξ : ι → Fin m → ℝ, ConservedTransfer ξ →
        ∑ a, ∑ i, (B.phase a).μ i B.t * ξ a i = 0) ↔
      (∀ a i, (B.phase a).μ i B.t = (B.phase a0).μ i B.t)) := by
  classical
  exact (chemical_stationary_iff a0 B).trans (mu_eq_iff_base a0 (fun a i => (B.phase a).μ i B.t))

/-! ## Concrete non-empty witnesses / 具体非空见证 -/

namespace Examples

/-- Concrete right-hand nonreacting model with $C=2$, $P=2$: the phase rule
gives $F=2$ and the fixed-`T,p` count gives $F'=0$. -/
noncomputable def witnessModel : GibbsPhaseRule.NonReactingEquilibrium where
  components := 2
  phases := 2
  components_pos := by norm_num
  phases_pos := by norm_num
  coexistence_admissible := by norm_num
  variableCount := 6
  thermalConstraints := 1
  mechanicalConstraints := 1
  chemicalConstraints := 2
  variableCount_eq := by norm_num
  thermalConstraints_eq := by norm_num
  mechanicalConstraints_eq := by norm_num
  chemicalConstraints_eq := by norm_num

/-- Phase A of the concrete two-phase witness: $T=2$, $p=5$,
$n=(t,1-t)$, $\mu=(3,5)$, $U=-2t$.  The first law holds because
$U'=-2=3\cdot1+5\cdot(-1)$. -/
noncomputable def phaseA : Legendre.Process 2 where
  T := fun _ => 2
  T' := fun _ => 0
  p := fun _ => 5
  p' := fun _ => 0
  S := fun _ => 1
  S' := fun _ => 0
  V := fun _ => 1
  V' := fun _ => 0
  U := fun t => -2 * t
  n := fun i t => if i = 0 then t else 1 - t
  n' := fun i _ => if i = 0 then (1 : ℝ) else -1
  μ := fun i _ => if i = 0 then (3 : ℝ) else 5
  hasDeriv_T := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (2 : ℝ)))
  hasDeriv_p := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (5 : ℝ)))
  hasDeriv_S := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (1 : ℝ)))
  hasDeriv_V := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (1 : ℝ)))
  hasDeriv_n := by
    intro i t
    fin_cases i
    · simpa using (hasDerivAt_id' t)
    · have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have h0 := (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub (hasDerivAt_id' t)
        convert h0 using 1
        norm_num
      simpa using h
  first_law := by
    intro t
    have hU : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2)
    convert hU using 1
    simp [Fin.sum_univ_two]
    norm_num

/-- Phase B of the concrete two-phase witness: $T=2$, $p=5$,
$n=(1-t,t)$, $\mu=(3,5)$, $U=2t$.  The first law holds because
$U'=2=3\cdot(-1)+5\cdot1$. -/
noncomputable def phaseB : Legendre.Process 2 where
  T := fun _ => 2
  T' := fun _ => 0
  p := fun _ => 5
  p' := fun _ => 0
  S := fun _ => 1
  S' := fun _ => 0
  V := fun _ => 1
  V' := fun _ => 0
  U := fun t => 2 * t
  n := fun i t => if i = 0 then 1 - t else t
  n' := fun i _ => if i = 0 then (-1 : ℝ) else 1
  μ := fun i _ => if i = 0 then (3 : ℝ) else 5
  hasDeriv_T := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (2 : ℝ)))
  hasDeriv_p := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (5 : ℝ)))
  hasDeriv_S := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (1 : ℝ)))
  hasDeriv_V := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (1 : ℝ)))
  hasDeriv_n := by
    intro i t
    fin_cases i
    · have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have h0 := (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub (hasDerivAt_id' t)
        convert h0 using 1
        norm_num
      simpa using h
    · simpa using (hasDerivAt_id' t)
  first_law := by
    intro t
    have hU : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    convert hU using 1
    simp [Fin.sum_univ_two]
    norm_num

/-- The equilibrium two-phase bridge at $t=0$: both phases have
$\mu=(3,5)$, so the chemical potentials agree across phases. -/
noncomputable def bridgeEq : PhaseBridge witnessModel 2 (Fin 2) where
  phase := fun a => if a = 0 then phaseA else phaseB
  t := 0
  commonT := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [phaseA, phaseB]
  commonP := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [phaseA, phaseB]
  components_eq := rfl
  card_phases := by norm_num [witnessModel]

/-- A non-equilibrium phase B: same data as `phaseB` but with
$\mu_0=7$ and $U=4t$, so the first law still holds
($U'=4=3\cdot(-1)+7\cdot1$) while the two phases have different
chemical potentials. -/
noncomputable def phaseBNonEq : Legendre.Process 2 where
  T := fun _ => 2
  T' := fun _ => 0
  p := fun _ => 5
  p' := fun _ => 0
  S := fun _ => 1
  S' := fun _ => 0
  V := fun _ => 1
  V' := fun _ => 0
  U := fun t => 4 * t
  n := fun i t => if i = 0 then 1 - t else t
  n' := fun i _ => if i = 0 then (-1 : ℝ) else 1
  μ := fun i _ => if i = 0 then (3 : ℝ) else 7
  hasDeriv_T := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (2 : ℝ)))
  hasDeriv_p := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (5 : ℝ)))
  hasDeriv_S := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (1 : ℝ)))
  hasDeriv_V := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (1 : ℝ)))
  hasDeriv_n := by
    intro i t
    fin_cases i
    · have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have h0 := (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub (hasDerivAt_id' t)
        convert h0 using 1
        norm_num
      simpa using h
    · simpa using (hasDerivAt_id' t)
  first_law := by
    intro t
    have hU : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
      simpa using (hasDerivAt_id' t).const_mul 4
    convert hU using 1
    simp [Fin.sum_univ_two]
    norm_num

/-- The non-equilibrium two-phase bridge at $t=0$: phase 0 has $\mu_0=3$,
phase 1 has $\mu_0=7$. -/
noncomputable def bridgeNonEq : PhaseBridge witnessModel 2 (Fin 2) where
  phase := fun a => if a = 0 then phaseA else phaseBNonEq
  t := 0
  commonT := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [phaseA, phaseBNonEq]
  commonP := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [phaseA, phaseBNonEq]
  components_eq := rfl
  card_phases := by norm_num [witnessModel]

/-- Right-hand phase rule at the concrete model: $F=2$. -/
theorem witness_degrees : witnessModel.degreesOfFreedom = 2 := by
  calc
    witnessModel.degreesOfFreedom =
        (witnessModel.components : ℤ) - (witnessModel.phases : ℤ) + 2 :=
      GibbsPhaseRule.gibbs_phase_rule witnessModel
    _ = 2 := by norm_num [witnessModel]

/-- Right-hand fixed-`T,p` count at the concrete model: $F'=0$. -/
theorem witness_fixedTp : witnessModel.fixedTpDegreesOfFreedom = 0 := by
  calc
    witnessModel.fixedTpDegreesOfFreedom =
        (witnessModel.components : ℤ) - (witnessModel.phases : ℤ) :=
      GibbsPhaseRule.fixed_temperature_pressure witnessModel
        (by norm_num [witnessModel])
    _ = 0 := by norm_num [witnessModel]

/-- Right-hand chemical-constraint count at the concrete model: $C(P-1)=2$. -/
theorem witness_chemicalConstraints : witnessModel.chemicalConstraints = 2 := by
  rw [witnessModel.chemicalConstraints_eq]
  norm_num [witnessModel]

/-- The total Gibbs energy of the equilibrium bridge is the constant $6$. -/
theorem witness_totalG_eq : bridgeEq.totalG = fun _ => (6 : ℝ) := by
  funext s
  simp [PhaseBridge.totalG, bridgeEq, phaseA, phaseB, Legendre.Process.G,
    Fin.sum_univ_two]
  ring

/-- At chemical equilibrium the total Gibbs energy is stationary under the
concrete component-conserving transfer. -/
theorem witness_stationary : HasDerivAt bridgeEq.totalG 0 0 := by
  rw [witness_totalG_eq]
  exact hasDerivAt_const (x := (0 : ℝ)) (c := (6 : ℝ))

/-- Off chemical equilibrium the total Gibbs energy is not stationary: with
$\mu_0=(3,7)$ the derivative is $2$. -/
theorem witness_nonstationary : HasDerivAt bridgeNonEq.totalG 2 0 := by
  have hfun : bridgeNonEq.totalG = fun s : ℝ => 2 * s + 6 := by
    funext s
    simp [PhaseBridge.totalG, bridgeNonEq, phaseA, phaseBNonEq, Legendre.Process.G,
      Fin.sum_univ_two]
    ring
  rw [hfun]
  have h : HasDerivAt (fun s : ℝ => 2 * s + 6) 2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 6
  exact h

/-- The two phases of the equilibrium bridge have equal chemical potentials. -/
theorem witness_mu_eq :
    ∀ a b i, (bridgeEq.phase a).μ i bridgeEq.t =
      (bridgeEq.phase b).μ i bridgeEq.t := by
  intro a b i
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [bridgeEq, phaseA, phaseB]

/-- The two phases of the non-equilibrium bridge differ in the chemical
potential of species 0. -/
theorem witness_mu_ne :
    (bridgeNonEq.phase 0).μ 1 bridgeNonEq.t ≠
      (bridgeNonEq.phase 1).μ 1 bridgeNonEq.t := by
  simp [bridgeNonEq, phaseA, phaseBNonEq]

/-- Concrete instance of the main conclusions: right-hand counts, a stationary
equilibrium family, and a non-stationary family with unequal chemical
potentials. -/
theorem witness_Result :
    (witnessModel.degreesOfFreedom = 2) ∧
      (witnessModel.fixedTpDegreesOfFreedom = 0) ∧
      (witnessModel.chemicalConstraints = 2) ∧
      (HasDerivAt bridgeEq.totalG 0 0) ∧
      (HasDerivAt bridgeNonEq.totalG 2 0) ∧
      (∀ a b i, (bridgeEq.phase a).μ i bridgeEq.t =
        (bridgeEq.phase b).μ i bridgeEq.t) ∧
      ((bridgeNonEq.phase 0).μ 1 bridgeNonEq.t ≠
        (bridgeNonEq.phase 1).μ 1 bridgeNonEq.t) :=
  ⟨witness_degrees, witness_fixedTp, witness_chemicalConstraints,
    witness_stationary, witness_nonstationary, witness_mu_eq, witness_mu_ne⟩

end Examples

end ChemRelation
