/-
  ChemLean relation task — bridge definitions and symbol mappings.

  LEFT  endpoint: TH-000088 v3 (Thomas–Reiche–Kuhn oscillator-strength sum rule,
                  `sub_292b4459d0e79bd249270a80`)
  RIGHT endpoint: TH-000098 v3 (fluorescence anisotropy and the Perrin
                  rotational-diffusion relation, `sub_c122910aeee5b899297a9df3`)

  The two accepted interfaces share one physical object but no primitive symbol:
  a single electronic transition `0 ↔ 1` carried by one transition dipole.  The
  left interface records only its *magnitude* (the matrix element `x 1 0`, which
  enters the oscillator strength, together with the sum rule that fixes the
  total strength).  The right interface records only its *orientation* (the
  fixed angle `β` between the absorption and emission dipoles) together with the
  rotational dynamics that depolarises the emission.

  This file fixes the candidate symbol mapping between the two interfaces and
  states the two bridge premises explicitly as `Prop`s (`ParallelDipoles`,
  `SharedRelaxation`).  Neither bridge is assumed anywhere: both enter every
  composition theorem as hypotheses, and the report records them as premise
  gaps.  The concrete witnesses at the end are closed terms, so the candidate
  space is demonstrably non-empty.
-/
import ChemLean.Kernel.Units
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-! ### Shared model class: one two-level emitter seen by both interfaces -/

/-- A single two-level fluorophore described jointly by the two interfaces.

    The fields `me`, `hbarSq`, `E`, `x` are exactly the data of the left
    interface (the finite basis is `Fin 2`, the ground state is index `0`); the
    fields `beta`, `tau`, `theta`, `I0` are exactly the parameters of the right
    interface.  Nothing here is a new physical assumption: the structure only
    records that both interfaces are read on *one and the same* emitter. -/
structure TwoLevelEmitter where
  /-- Electron mass parameter `mₑ` (left card; `kg` in the card's reading). -/
  me : ℝ
  /-- `ℏ²` as the left card carries it (left card; `J² s²` in its reading). -/
  hbarSq : ℝ
  /-- Energies of the two levels (left card). -/
  E : Fin 2 → ℝ
  /-- Position matrix elements `x k n` (left card). -/
  x : Fin 2 → Fin 2 → ℝ
  /-- Angle `β` between absorption and emission dipoles (right card). -/
  beta : ℝ
  /-- Fluorescence lifetime `τ` (right card). -/
  tau : ℝ
  /-- Rotational correlation time `θ` (right card). -/
  theta : ℝ
  /-- Initial fluorescence amplitude `I₀` (right card). -/
  I0 : ℝ

/-! ### Symbol mapping: left magnitude ↔ right orientation/decay -/

/-- Symbol mapping (left → right): the transition matrix element `x 1 0` is read
    as the (single) transition-dipole amplitude of the emitter.  The left
    interface stores it as a real scalar because it only needs `|x 1 0|²`; the
    right interface needs its orientation `β` instead. -/
def transitionAmplitude (M : TwoLevelEmitter) : ℝ := M.x 1 0

/-- Symbol mapping (left → right): the oscillator strength of the single `0 → 1`
    line, i.e. the magnitude carried by the shared transition. -/
noncomputable def lineStrength (M : TwoLevelEmitter) : ℝ :=
  TRK.oscillatorStrength M.me M.hbarSq M.E M.x 1 0

/-- Symbol mapping (left): the total oscillator strength out of the ground state,
    summed over the complete (`Fin 2`) basis. -/
noncomputable def totalStrength (M : TwoLevelEmitter) : ℝ :=
  TRK.trkSum M.me M.hbarSq M.E M.x 0

/-- Symbol mapping (left): the sum-rule kernel `∑ₖ (E k − E 0)|x k 0|²`, i.e. half
    the diagonal double commutator of the left card. -/
noncomputable def sumKernel (M : TwoLevelEmitter) : ℝ :=
  TRK.dipoleWeight M.E M.x 0

/-- Symbol mapping (right): the fundamental anisotropy `r₀ = (3cos²β − 1)/5` of
    the emitter, a function of the dipole orientation only. -/
noncomputable def fundamentalAnisotropy (M : TwoLevelEmitter) : ℝ :=
  ANISO.r0 M.beta

/-- Symbol mapping (right): the intensity-weighted steady-state anisotropy
    `r̄ = ∫ I r / ∫ I` of the emitter at its own `τ`, `θ`. -/
noncomputable def steadyAnisotropy (M : TwoLevelEmitter) : ℝ :=
  ANISO.steadyAnisotropy M.I0 M.tau (ANISO.r0 M.beta) M.theta

/-- Symbol mapping (right): the steady-state anisotropy read as a function of the
    rotational correlation time `θ`, with all other parameters held fixed.  It
    is the function whose `θ → ∞` limit is the rigid-emitter value `r₀`. -/
noncomputable def steadyAnisotropyAt (M : TwoLevelEmitter) (theta : ℝ) : ℝ :=
  ANISO.steadyAnisotropy M.I0 M.tau (ANISO.r0 M.beta) theta

/-! ### Left-interface hypotheses, as predicates on the shared model -/

/-- The left card's reality/hermiticity hypothesis on the position matrix. -/
def HermitianData (M : TwoLevelEmitter) : Prop :=
  TRK.HermitianElements M.x

/-- The left card's saturation hypothesis: non-zero `mₑ`, `ℏ²` and the canonical
    double-commutator value `⟨0|[x,[H,x]]|0⟩ = ℏ²/mₑ` (the left card's explicit
    hypothesis `CanonicalCommutator`). -/
def Saturated (M : TwoLevelEmitter) : Prop :=
  M.me ≠ 0 ∧ M.hbarSq ≠ 0 ∧ TRK.CanonicalCommutator M.me M.hbarSq M.E M.x 0

/-! ### Bridge premises -/

/-- **Bridge premise BP1** (parallel dipoles): the absorption and emission
    dipoles of the two-level emitter are parallel, i.e. `β = 0`.

    The left interface proves that absorption and emission share the *same*
    matrix element (`x 1 0 = x 0 1`, from `TRK.HermitianElements`), which fixes
    the dipole *magnitude* to be common; it does not record any orientation, so
    `β = 0` itself is not derivable in either package and is carried as an
    explicit hypothesis here.  If BP1 fails, `r₀` is free (see
    `ChemRelation.bridgeNecessary`). -/
def ParallelDipoles (M : TwoLevelEmitter) : Prop :=
  M.beta = 0

/-- **Bridge premise BP2** (shared relaxation): the Perrin lifetime `τ`, the
    rotational correlation time `θ` and the intensity amplitude `I₀` refer to
    this same emitter and are physical (`τ > 0`, `θ > 0`, `I₀ ≠ 0`).

    Neither interface contains a declaration linking the left spectral data to
    the right rotational dynamics; the identification is a bridge premise. -/
def SharedRelaxation (M : TwoLevelEmitter) : Prop :=
  0 < M.tau ∧ 0 < M.theta ∧ M.I0 ≠ 0

/-! ### Identity of data, used to state independence precisely -/

/-- Two emitters carry the same left-interface data. -/
def SameLeftData (M M' : TwoLevelEmitter) : Prop :=
  M'.me = M.me ∧ M'.hbarSq = M.hbarSq ∧ M'.E = M.E ∧ M'.x = M.x

/-- Two emitters carry the same right-interface data. -/
def SameRightData (M M' : TwoLevelEmitter) : Prop :=
  M'.beta = M.beta ∧ M'.tau = M.tau ∧ M'.theta = M.theta ∧ M'.I0 = M.I0

/-! ### Concrete witnesses (closed terms) -/

/-- Witness energies: `E = (0, 1)`, the same two-level spectrum as the left
    package's nonvanishing witness. -/
def wE : Fin 2 → ℝ := ![0, 1]

/-- Witness position matrix: `x 0 1 = x 1 0 = 2`, diagonal zero — exactly the
    left package's two-level witness. -/
def wX : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![2, 0]]

/-- Truncated (diagonal-only) position matrix: all entries zero. -/
def wZero : Fin 2 → Fin 2 → ℝ := fun _ _ => 0

/-- **The composite witness emitter**: `mₑ = 1`, `ℏ² = 8`, `E = (0,1)`,
    `x 0 1 = 2` (the left package's canonical two-level witness), `β = 0`,
    `τ = 1`, `θ = 4`, `I₀ = 1` (the right package's canonical Perrin witness
    `steadyAnisotropy 1 1 (2/5) 4 = 8/25`). -/
def wEmitter : TwoLevelEmitter where
  me := 1
  hbarSq := 8
  E := wE
  x := wX
  beta := 0
  tau := 1
  theta := 4
  I0 := 1

/-- The same emitter with the dipoles at `β = π/2`: identical left data, different
    orientation. -/
noncomputable def wEmitterPerp : TwoLevelEmitter := { wEmitter with beta := Real.pi / 2 }

/-- The same emitter with the truncated (diagonal-only) position matrix:
    identical right data, different left data. -/
def wEmitterTruncated : TwoLevelEmitter := { wEmitter with x := wZero }

end ChemRelation
