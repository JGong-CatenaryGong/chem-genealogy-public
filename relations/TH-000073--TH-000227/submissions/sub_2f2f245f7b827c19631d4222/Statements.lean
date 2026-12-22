import Definitions
import Mathlib.Tactic.NormNum

/-!
# Statements for the KS-DFT / adiabatic-connection relation

The main declaration `ChemRelation.Result` is a conditional composition: an
explicit bridge `KSACBridge` supplies a left Kohn–Sham data set and a right
density-fixed adiabatic-connection path, together with the density/state
decoding and the exchange–correlation identification.  Under that bridge the
left orbital balance and energy decomposition are placed alongside the right
adiabatic-connection integral identity.  The module also contains the
compatibility boundary (the bridge identification is not supplied by the left
self-consistency alone) and a concrete non-empty witness built from the right
`linearWitness` and a trivial left self-consistent fixed point.
-/

namespace ChemRelation

open MeasureTheory Set
open scoped ComplexConjugate

/-- **Main conditional-composition result.**

For every bridge `B`, the left self-consistent equations and their orbital
balance hold, the right adiabatic-connection correlation integral and
`E_xc = E_c + E_x` decomposition hold, and the bridge identification makes the
left exchange–correlation functional value equal to the right decomposition
`E_c + E_x`.  Consequently the left energy functional, evaluated at the bridge
density, has the right decomposition as its exchange–correlation term.

This is not an unconditional equivalence: the fields
`density_compat`, `endpoint_state`, and `xc_matches` remain explicit premises
and are recorded in `bridge_premises` / `premise_gaps`. -/
theorem Result (B : KSACBridge) :
    KSDFT.selfConsistent B.lap B.ext B.vj B.vxc B.rho B.orb B.eps ∧
      (∀ pos : KSDFT.Space,
        (∑ idx : Fin B.n, (B.eps idx : ℂ) * (Complex.normSq (B.orb idx pos) : ℂ)) =
          (∑ idx : Fin B.n,
              (-(1 / 2 : ℂ) * B.lap (B.orb idx) pos) * conj (B.orb idx pos)) +
            ((B.ext pos + B.vj B.rho pos + B.vxc B.rho pos : ℝ) : ℂ) *
              (B.rho pos : ℂ)) ∧
      (ChemLean.ACHYB.correlationEnergy B.P =
        ∫ lam in (0 : ℝ)..1,
          (ChemLean.ACHYB.couplingEE B.P lam - ChemLean.ACHYB.couplingEE B.P 0)) ∧
      (ChemLean.ACHYB.xcEnergy B.P =
        ChemLean.ACHYB.correlationEnergy B.P + ChemLean.ACHYB.exactExchange B.P) ∧
      (B.xc B.rho =
        ChemLean.ACHYB.correlationEnergy B.P + ChemLean.ACHYB.exactExchange B.P) ∧
      ((KSDFT.energy B.kin B.hartree B.xc B.ext B.rho).val =
        B.kin B.rho + B.hartree B.rho +
          (∫ pos : KSDFT.Space, B.ext pos * B.rho pos) +
            ChemLean.ACHYB.correlationEnergy B.P +
              ChemLean.ACHYB.exactExchange B.P) := by
  refine ⟨B.hsc, ?_, ?_, ?_, ?_, ?_⟩
  · intro pos
    exact KSDFT.occupied_balance B.hsc pos
  · exact ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling B.P
  · exact ChemLean.ACHYB.xcEnergy_eq_correlationEnergy_add_exactExchange B.P
  · rw [B.xc_matches]
    exact ChemLean.ACHYB.xcEnergy_eq_correlationEnergy_add_exactExchange B.P
  · have hxc := B.xc_matches
    have hdecomp :=
      ChemLean.ACHYB.xcEnergy_eq_correlationEnergy_add_exactExchange B.P
    simp only [KSDFT.energy, hxc, hdecomp]
    ring

/-- A concrete non-empty bridge: the right `linearWitness` path together with a
one-orbital left self-consistent fixed point.  The left self-consistency is
satisfied with zero operator and zero potentials; the bridge identifies the
constant left exchange–correlation functional `3` with the witness value
`xcEnergy linearWitness = 3`. -/
noncomputable def witnessBridge : KSACBridge where
  P := ChemLean.ACHYB.linearWitness
  n := 1
  lap := fun _ => 0
  ext := fun _ => 0
  vj := fun _ _ => 0
  vxc := fun _ _ => 0
  rho := fun _ => 1
  orb := fun _ _ => 1
  eps := fun _ => 0
  hsc := by
    refine ⟨?_, ?_⟩
    · funext pos
      simp [KSDFT.density]
    · intro idx pos
      simp [KSDFT.hamiltonian]
  kin := fun _ => 0
  hartree := fun _ => 0
  xc := fun _ => 3
  toRightDensity := fun _ => ()
  decode := fun _ idx => fun _ => 1
  density_compat := rfl
  endpoint_state := rfl
  xc_matches := by
    rw [ChemLean.ACHYB.linearWitness_xcEnergy]

/-- Concrete non-empty witness: a bridge exists, and its left/right
exchange–correlation values are the nontrivial numbers `3`, `2`, and `1`. -/
theorem witness :
    ∃ B : KSACBridge,
      B.xc B.rho = 3 ∧
        ChemLean.ACHYB.exactExchange B.P = 2 ∧
          ChemLean.ACHYB.correlationEnergy B.P = 1 ∧
            B.xc B.rho =
              ChemLean.ACHYB.correlationEnergy B.P +
                ChemLean.ACHYB.exactExchange B.P := by
  refine ⟨witnessBridge, ?_, ?_, ?_, ?_⟩
  · simp [witnessBridge]
  · simp [witnessBridge, ChemLean.ACHYB.linearWitness_exactExchange]
  · simp [witnessBridge, ChemLean.ACHYB.linearWitness_correlationEnergy]
  · simp [witnessBridge, ChemLean.ACHYB.linearWitness_exactExchange,
      ChemLean.ACHYB.linearWitness_correlationEnergy]
    norm_num

private def pointZero : KSDFT.Space := fun _ => 0

/-- Compatibility boundary for the bridge: left self-consistency alone does
not produce the right path's global minimizer field.  A concrete left
self-consistent fixed point is shown not to minimize an admissible energy
functional, matching the left premise gap G2. -/
theorem selfConsistent_not_implies_minimizes :
    ∃ (rho : KSDFT.Density) (orb : Fin 1 → KSDFT.Orbital)
      (eps : Fin 1 → ℝ) (kin hartree xc : KSDFT.Density → ℝ)
      (ext : KSDFT.Density),
      KSDFT.selfConsistent (fun _ => 0) ext (fun _ _ => 0) (fun _ _ => 0)
          rho orb eps ∧
        ¬ KSDFT.minimizes (fun _ => True)
            (fun dens => (KSDFT.energy kin hartree xc ext dens).val) rho := by
  refine ⟨fun _ => 1, fun _ _ => 1, fun _ => 0,
    fun dens => - dens pointZero, fun _ => 0, fun _ => 0, fun _ => 0,
    ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · funext pos
      simp [KSDFT.density]
    · intro idx pos
      simp [KSDFT.hamiltonian]
  · intro hmin
    have hle := hmin.2 (fun _ => 2) trivial
    simp [KSDFT.energy] at hle

/-- Exclusion point for the bridge: if the left exchange–correlation
functional is identically zero, no bridge with the right `linearWitness` path
(whose `E_xc` is `3`) can satisfy the explicit bridge premise `xc_matches`.
Thus that premise is independent and cannot be discharged from left
self-consistency. -/
theorem no_bridge_with_zero_xc :
    ¬ ∃ B : KSACBridge,
      B.P = ChemLean.ACHYB.linearWitness ∧ B.xc = (fun _ => 0) := by
  rintro ⟨B, hP, hxc⟩
  have hm := B.xc_matches
  rw [hP, ChemLean.ACHYB.linearWitness_xcEnergy, hxc] at hm
  norm_num at hm

end ChemRelation
