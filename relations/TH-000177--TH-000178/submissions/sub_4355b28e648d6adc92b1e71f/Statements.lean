/-
Relation TH-000177 → TH-000178 — main statement, boundary lemmas and witness.

`ChemRelation.Result` states the strictly proved conditional composition:
the left Maxwell–Boltzmann second-moment and ordering results, combined with
the kinetic-pressure bridge premise `bridgePremise` and the kernel identity
`R = N_A k_B`, force the right pure-gas isotherm to satisfy the ideal-gas
condition `Z = 1`, so that the right ideal-gas theorem
`ACT.ideal_gas_fugacity_activity` applies with its conclusions `φ = 1`,
`a(P) = P/P°`, and non-constancy of activity.
-/
import Proofs

namespace ChemRelation

open ChemLean.Kernel ChemLean.MBD ACT MeasureTheory Filter
open scoped Topology Interval

noncomputable section

/-- **Main relation result: conditional composition TH-000177 → TH-000178.**

Hypotheses:
* `C : ChemLean.Kernel.PhysicalConstants` — kernel constants with `R = N_A k_B`
  and positivity of `R`, `k_B`, `N_A`;
* `m > 0`, `T > 0` — molecular mass and temperature of the left theory;
* `Vm : ℝ → ℝ` with `hV : bridgePremise C m T Vm` — the kinetic-pressure bridge
  `P V_m(P) = (1/3) N_A m ∫₀^∞ v² f(v) dv`;
* `Pstd > 0` — the fixed reference pressure of the right theory.

Conclusions:
1. left second moment: `∫₀^∞ v² f(v) dv = 3 k_B T / m`, obtained from
   `ChemLean.MBD.speedDensityMT_rmsSpeed`;
2. left ordering: `v_mp < v̄ < v_rms`, from `ChemLean.MBD.speedOrderingMT`;
3. the composed isotherm `bridgeIsotherm C m T hm hT Vm hV` satisfies `Z = 1`;
4–6. its fugacity coefficient, activity, and activity non-constancy are the
   conclusions of `ACT.ideal_gas_fugacity_activity`. -/
theorem Result (C : PhysicalConstants) (m T : ℝ) (hm : 0 < m) (hT : 0 < T)
    (Vm : ℝ → ℝ) (hV : bridgePremise C m T Vm)
    (Pstd : ℝ) (hPstd : 0 < Pstd) :
    (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * ChemLean.MBD.speedDensityMT C.kB m T v =
        3 * C.kB * T / m) ∧
      (ChemLean.MBD.mostProbableSpeed C.kB m T < ChemLean.MBD.meanSpeed C.kB m T ∧
        ChemLean.MBD.meanSpeed C.kB m T < ChemLean.MBD.rmsSpeed C.kB m T) ∧
      (∀ ⦃P : ℝ⦄, 0 < P → (bridgeIsotherm C m T hm hT Vm hV).Z P = 1) ∧
      (∀ ⦃P : ℝ⦄, 0 < P → (bridgeIsotherm C m T hm hT Vm hV).phi P = 1) ∧
      (∀ ⦃P : ℝ⦄, 0 < P →
        (bridgeIsotherm C m T hm hT Vm hV).activity Pstd P = P / Pstd) ∧
      (∃ P : ℝ, 0 < P ∧ (bridgeIsotherm C m T hm hT Vm hV).activity Pstd P ≠ 1) := by
  obtain ⟨hphi, hact, hnon⟩ := idealGas_branch_of_bridge C m T hm hT Vm hV hPstd
  refine ⟨secondMoment_eq C m T hm hT,
    ChemLean.MBD.speedOrderingMT C.kB m T C.kB_pos hm hT, ?_, ?_, ?_, ?_⟩
  · intro P hP
    exact bridgeIsotherm_Z_eq_one C m T hm hT Vm hV hP
  · exact hphi
  · exact hact
  · exact hnon

/-- **Compatibility boundary / exclusion point.** The right pure-gas interface
alone does not entail the ideal-gas condition `Z = 1`: `nonIdealIsotherm`
satisfies every field of `ACT.PureGasIsotherm` while `Z 1 = 2` and
`φ 1 = exp 1 ≠ 1`.  Hence the bridge premise `bridgePremise` is a genuine
additional hypothesis, not a definitional consequence of the right interface. -/
theorem boundary_exclusion_point :
    nonIdealIsotherm.Z 1 = 2 ∧ nonIdealIsotherm.phi 1 = Real.exp 1 ∧
      nonIdealIsotherm.Z 1 ≠ 1 ∧ nonIdealIsotherm.phi 1 ≠ 1 :=
  nonIdealIsotherm_not_ideal

/-- **Non-empty concrete witness.** The constants `C = witnessConstants`,
`m = T = 1`, `Vm(P) = 1/P`, `P° = 1` satisfy the bridge premise and realize
`Z(2) = 1`, `φ(2) = 1`, and `a(2) = 2 ≠ 1`. -/
theorem witness_concrete :
    bridgePremise witnessConstants 1 1 (fun P : ℝ => 1 / P) ∧
      witnessIsotherm.Z 2 = 1 ∧ witnessIsotherm.phi 2 = 1 ∧
      witnessIsotherm.activity 1 2 = 2 ∧ witnessIsotherm.activity 1 2 ≠ 1 := by
  have hZ : witnessIsotherm.Z 2 = 1 := by
    simpa [witnessIsotherm] using
      bridgeIsotherm_Z_eq_one witnessConstants 1 1 (by norm_num) (by norm_num)
        (fun P : ℝ => 1 / P) witnessBridge (by norm_num)
  exact ⟨witnessBridge, hZ, witness_phi_two, witness_activity_one_two,
    witness_activity_two_ne_one⟩

end

end ChemRelation