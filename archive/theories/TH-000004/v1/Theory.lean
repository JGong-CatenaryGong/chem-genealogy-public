/-
  M1 discrete-time core for the classical fluctuation-dissipation /
  Green-Kubo relation.

  The continuum statement and its scope are recorded in
  audit/theory-cards/FDT.json.  This file is a discrete-time,
  integer-valued specialization used to pin the algebraic shape of the
  response-correlation identity, the exact finite telescoping identity,
  the plateau boundary, and the support of the Markovian kernel.  It
  does not assert the continuum theorem, an analytic convergence result,
  or any identification with a Kramers rate.

  The generic `CompChemGenealogy.Core.ExactChannel` API is used for the
  lag-zero kernel observation: the collision witness below is a
  non-identifiability statement about a declared exact channel, not a
  numerical failure.

  All comments are in English.
-/
import CompChemGenealogy.Core.Decoder
import Mathlib.Tactic.Ring

namespace CompChemGenealogy.Theories.FDT

/-- A discrete-time equilibrium correlation model.

`beta` is a positive scaled inverse temperature `1/(k_B T)`.  The
correlation sequence is a stand-in for the continuum correlation
`C_AB(t) = <delta A(t) delta B(0)>`: the time argument is on the
observed quantity `A`, and `B` is evaluated at the earlier time 0.  No
analytic regularity is assumed at this stage.  `zeroPos` records the
physical normalization `C_AB(0) > 0` for the autocorrelation branch used
by the non-vacuity witnesses. -/
structure CorrelationModel where
  beta : Int
  betaPos : 0 < beta
  correlation : Nat → Int
  zeroPos : 0 < correlation 0

/-- Forward difference of a correlation sequence. -/
def forwardDifference (C : Nat → Int) (n : Nat) : Int :=
  C (n + 1) - C n

/-- Discrete-time classical FDT response:
`response(n) = - beta * forwardDifference(C, n)`.

`forwardDifference` advances the first time argument of
`C_AB(t) = <delta A(t) delta B(0)>`, so this is the finite-difference
analogue of `chi_AB(t) = - beta dC_AB/dt` for `t > 0`.  It is not the
transposed form `beta <delta Adot(0) delta B(t)>`; the ordering is part
of the convention. -/
def response (M : CorrelationModel) (n : Nat) : Int :=
  - M.beta * forwardDifference M.correlation n

/-- Finite sum of an integer sequence, `sumRange f N = sum_{n < N} f n`. -/
def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => sumRange f N + f N

/-- Finite Green-Kubo partial sum of a discrete response sequence. -/
def greenKuboPartial (M : CorrelationModel) (N : Nat) : Int :=
  sumRange (response M) N

/-- The finite partial sum advances by one response value. -/
theorem greenKuboPartial_succ (M : CorrelationModel) (N : Nat) :
    greenKuboPartial M (N + 1) = greenKuboPartial M N + response M N :=
  rfl

/-- Telescoping identity for a forward difference. -/
theorem sumRange_forwardDifference (C : Nat → Int) :
    ∀ N, sumRange (fun n => C (n + 1) - C n) N = C N - C 0
  | 0 => by simp [sumRange]
  | N + 1 => by
      simp [sumRange, sumRange_forwardDifference C N]

/-- A constant factor pulls out of a finite sum. -/
theorem sumRange_neg_mul (a : Int) (f : Nat → Int) :
    ∀ N, sumRange (fun n => -a * f n) N = -a * sumRange f N
  | 0 => by simp [sumRange]
  | N + 1 => by
      simp only [sumRange]
      rw [sumRange_neg_mul a f N]
      ring

/-- Finite discrete Green-Kubo identity: the partial sum of the response
is the scaled endpoint difference of the correlation sequence. -/
theorem greenKuboPartial_eq (M : CorrelationModel) (N : Nat) :
    greenKuboPartial M N = -M.beta * (M.correlation N - M.correlation 0) := by
  unfold greenKuboPartial response forwardDifference
  rw [sumRange_neg_mul]
  rw [sumRange_forwardDifference]

/-- The plateau value predicted by the discrete FDT when the correlation
decays to zero. -/
def greenKuboLimit (M : CorrelationModel) : Int :=
  M.beta * M.correlation 0

/-- The partial sum written as the plateau value minus the scaled tail. -/
theorem greenKuboPartial_eq_limit_sub (M : CorrelationModel) (N : Nat) :
    greenKuboPartial M N = greenKuboLimit M - M.beta * M.correlation N := by
  rw [greenKuboPartial_eq]
  unfold greenKuboLimit
  ring

/-- A discrete limit predicate for integer sequences. -/
def TendsTo (f : Nat → Int) (limit : Int) : Prop :=
  ∀ ε : Nat, 0 < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → (f N - limit).natAbs < ε

/-- Convergence to zero, the tail condition for the plateau boundary. -/
def TendsToZero (f : Nat → Int) : Prop :=
  ∀ ε : Nat, 0 < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → (f N).natAbs < ε

/-- A sequence is eventually zero. -/
def EventuallyZero (f : Nat → Int) : Prop :=
  ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → f N = 0

/-- Convergence to a limit is convergence to zero of the difference. -/
theorem tendsTo_iff_tendsToZero_sub (f : Nat → Int) (limit : Int) :
    TendsTo f limit ↔ TendsToZero (fun n => f n - limit) :=
  Iff.rfl

/-- A sequence that is eventually zero converges to zero. -/
theorem tendsToZero_of_eventuallyZero {f : Nat → Int} (h : EventuallyZero f) :
    TendsToZero f := by
  obtain ⟨N0, hN0⟩ := h
  intro ε hε
  refine ⟨N0, fun N hN => ?_⟩
  rw [hN0 N hN]
  simpa using hε

/-- A discrete limit is unique: a natural-number error smaller than one
forces exact equality at a sufficiently large index. -/
theorem TendsTo.unique {f : Nat → Int} {a b : Int}
    (ha : TendsTo f a) (hb : TendsTo f b) : a = b := by
  obtain ⟨Na, haN⟩ := ha 1 (by norm_num)
  obtain ⟨Nb, hbN⟩ := hb 1 (by norm_num)
  let N := max Na Nb
  have ha' : (f N - a).natAbs < 1 := haN N (le_max_left _ _)
  have hb' : (f N - b).natAbs < 1 := hbN N (le_max_right _ _)
  have hfa : f N = a := by
    have hzero : (f N - a).natAbs = 0 := by omega
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)
  have hfb : f N = b := by
    have hzero : (f N - b).natAbs = 0 := by omega
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)
  rw [← hfa, hfb]


/-- Integer one-step pulse witness: `beta = 2`, `C_0 = 1`, and zero
correlation at every positive lag. -/
def oneStepPulse : CorrelationModel where
  beta := 2
  betaPos := by decide
  correlation := fun n => if n = 0 then 1 else 0
  zeroPos := by decide

/-- The one-step pulse has response 2 at lag zero. -/
theorem oneStepPulse_response_zero : response oneStepPulse 0 = 2 := by
  unfold response forwardDifference oneStepPulse
  norm_num

/-- The one-step pulse has zero response at lag one. -/
theorem oneStepPulse_response_one : response oneStepPulse 1 = 0 := by
  unfold response forwardDifference oneStepPulse
  norm_num

/-- The one-step partial sum at `N = 1` is the plateau value. -/
theorem oneStepPulse_partial_one : greenKuboPartial oneStepPulse 1 = 2 := by
  simp [greenKuboPartial, sumRange, response, forwardDifference, oneStepPulse]

/-- The one-step plateau value is 2. -/
theorem oneStepPulse_limit : greenKuboLimit oneStepPulse = 2 := by
  unfold greenKuboLimit oneStepPulse
  norm_num

/-- The one-step pulse reaches the plateau exactly at `N = 1`. -/
theorem oneStepPulse_partial_eq_limit :
    greenKuboPartial oneStepPulse 1 = greenKuboLimit oneStepPulse := by
  rw [oneStepPulse_partial_one, oneStepPulse_limit]

/-- Integer two-step witness with `beta = 1`, `C = (2, 1, 0)`.  It is a
scaled integer form of the card's `(1, 1/2, 0)` two-step correlation
with `beta = 2`: the response values, partial sums, and plateau value
are the same, and the intermediate response is not the one-step pulse. -/
def twoStepScaled : CorrelationModel where
  beta := 1
  betaPos := by decide
  correlation := fun n => if n = 0 then 2 else if n = 1 then 1 else 0
  zeroPos := by decide

/-- The two-step scaled response at lag zero. -/
theorem twoStepScaled_response_zero : response twoStepScaled 0 = 1 := by
  unfold response forwardDifference twoStepScaled
  norm_num

/-- The two-step scaled response at lag one. -/
theorem twoStepScaled_response_one : response twoStepScaled 1 = 1 := by
  unfold response forwardDifference twoStepScaled
  norm_num

/-- The two-step scaled partial sum at `N = 2` is the plateau value. -/
theorem twoStepScaled_partial_two : greenKuboPartial twoStepScaled 2 = 2 := by
  simp [greenKuboPartial, sumRange, response, forwardDifference, twoStepScaled]

/-- The two-step scaled plateau value is 2. -/
theorem twoStepScaled_limit : greenKuboLimit twoStepScaled = 2 := by
  unfold greenKuboLimit twoStepScaled
  norm_num

/-- A finite cutoff before the tail vanishes is not the plateau value. -/
theorem twoStepScaled_partial_one_ne_limit :
    greenKuboPartial twoStepScaled 1 ≠ greenKuboLimit twoStepScaled := by
  simp [greenKuboPartial, sumRange, response, forwardDifference, greenKuboLimit,
    twoStepScaled]

/-- The plateau value is strictly positive on the declared domain. -/
theorem greenKuboLimit_pos (M : CorrelationModel) : 0 < greenKuboLimit M := by
  unfold greenKuboLimit
  exact Int.mul_pos M.betaPos M.zeroPos

/-- The Green-Kubo plateau proposition for a correlation model. -/
def greenKuboPlateau (M : CorrelationModel) : Prop :=
  TendsTo (greenKuboPartial M) (greenKuboLimit M)

/-- Under the plateau premise, the plateau limit is unique. -/
theorem greenKuboLimit_unique (M : CorrelationModel) {L : Int}
    (hplateau : greenKuboPlateau M)
    (h : TendsTo (greenKuboPartial M) L) : L = greenKuboLimit M :=
  TendsTo.unique h hplateau

/-- The plateau boundary: convergence of the finite partial sums to the
plateau value is exactly convergence to zero of the scaled correlation
tail.  This is a discrete algebraic equivalence, not a continuum
Green-Kubo theorem. -/
theorem greenKuboPlateau_iff_scaledTail (M : CorrelationModel) :
    greenKuboPlateau M ↔ TendsToZero (fun N => M.beta * M.correlation N) := by
  constructor
  · intro h ε hε
    obtain ⟨N0, hN0⟩ := h ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have hdiff : greenKuboPartial M N - greenKuboLimit M =
        -(M.beta * M.correlation N) := by
      rw [greenKuboPartial_eq_limit_sub]
      ring
    have := hN0 N hN
    rwa [hdiff, Int.natAbs_neg] at this
  · intro h ε hε
    obtain ⟨N0, hN0⟩ := h ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have hdiff : greenKuboPartial M N - greenKuboLimit M =
        -(M.beta * M.correlation N) := by
      rw [greenKuboPartial_eq_limit_sub]
      ring
    have := hN0 N hN
    rwa [hdiff, Int.natAbs_neg]

/-- A finite cutoff equals the plateau value exactly when the correlation
tail at that cutoff vanishes.  This is the exact discrete boundary: a
finite partial sum is not a plateau merely because it is large. -/
theorem greenKuboPartial_eq_limit_iff (M : CorrelationModel) (N : Nat) :
    greenKuboPartial M N = greenKuboLimit M ↔ M.correlation N = 0 := by
  constructor
  · intro h
    have hzero : M.beta * M.correlation N = 0 := by
      rw [greenKuboPartial_eq_limit_sub] at h
      omega
    exact (Int.mul_eq_zero.mp hzero).resolve_left (ne_of_gt M.betaPos)
  · intro h
    rw [greenKuboPartial_eq_limit_sub, h]
    ring

/-- If the correlation is eventually zero, the finite partial sums reach
the plateau exactly from that index onward. -/
theorem greenKuboPlateau_of_eventuallyZero (M : CorrelationModel)
    (h : EventuallyZero M.correlation) : greenKuboPlateau M := by
  rw [greenKuboPlateau_iff_scaledTail]
  obtain ⟨N0, hN0⟩ := h
  intro ε hε
  refine ⟨N0, fun N hN => ?_⟩
  change (M.beta * M.correlation N).natAbs < ε
  rw [hN0 N hN]
  simpa using hε

/-- A discrete white-noise (Markovian) memory kernel: a single
nonzero lag with value `2 * m * gamma`.  The continuous kernel is
`K(t) = 2 m gamma delta(t)`. -/
def markovianKernel (mass friction : Int) : Nat → Int :=
  fun n => if n = 0 then 2 * mass * friction else 0

/-- The Markovian kernel at lag zero. -/
theorem markovianKernel_zero (mass friction : Int) :
    markovianKernel mass friction 0 = 2 * mass * friction := by
  simp [markovianKernel]

/-- The Markovian kernel vanishes at every positive lag. -/
theorem markovianKernel_succ (mass friction n : Nat) :
    markovianKernel mass friction (n + 1) = 0 := by
  simp [markovianKernel]

/-- The support boundary of the Markovian kernel: every nonzero lag is
outside the support. -/
theorem markovianKernel_eq_zero_of_ne_zero (mass friction n : Nat) (hn : n ≠ 0) :
    markovianKernel mass friction n = 0 := by
  simp [markovianKernel, hn]

/-- A two-lag kernel with the same lag-zero value as a Markovian kernel
but a nonzero lag-one value.  It is the explicit kernel-boundary witness:
the zero-lag coefficient alone does not identify a memory kernel. -/
def twoLagKernel (mass friction : Int) : Nat → Int :=
  fun n => if n = 0 then 2 * mass * friction else if n = 1 then 1 else 0

/-- A memory-kernel model with a declared mass and friction parameter. -/
structure MemoryModel where
  mass : Int
  friction : Int
  kernel : Nat → Int
  massPos : 0 < mass
  frictionPos : 0 < friction

/-- The Markovian identification premise: the memory kernel is the
white-noise kernel.  Without this premise, a scalar friction from a
memory bath must not be identified with a Kramers parameter. -/
def markovianIdentification (M : MemoryModel) : Prop :=
  M.kernel = markovianKernel M.mass M.friction

/-- A concrete white-noise model. -/
def markovianWitness : MemoryModel where
  mass := 1
  friction := 1
  kernel := markovianKernel 1 1
  massPos := by decide
  frictionPos := by decide

/-- A concrete two-lag model with the same mass and friction. -/
def twoLagWitness : MemoryModel where
  mass := 1
  friction := 1
  kernel := twoLagKernel 1 1
  massPos := by decide
  frictionPos := by decide

/-- The white-noise model satisfies the Markovian identification. -/
theorem markovianWitness_identification : markovianIdentification markovianWitness :=
  rfl

/-- The two-lag model fails the Markovian identification. -/
theorem twoLagWitness_not_identification :
    ¬ markovianIdentification twoLagWitness := by
  intro h
  have h1 := congrFun h 1
  norm_num [markovianIdentification, twoLagWitness, markovianKernel, twoLagKernel] at h1

/-- The exact lag-zero channel on memory models.  The observation is only
the zero-lag kernel coefficient. -/
def lagZeroChannel : CompChemGenealogy.Core.ExactChannel MemoryModel Int where
  channelId := "fdt.kernel.lagZero"
  observe := fun M => M.kernel 0

/-- The lag-zero channel has a collision: two distinct memory models with
the same zero-lag coefficient.  Therefore the zero-lag channel does not
identify the kernel, and in particular does not identify the Markovian
premise. -/
def lagZeroCollision :
    CompChemGenealogy.Core.Collision lagZeroChannel Set.univ where
  left := markovianWitness
  right := twoLagWitness
  left_mem := Set.mem_univ _
  right_mem := Set.mem_univ _
  distinct := by
    intro h
    have hkernel : markovianWitness.kernel = twoLagWitness.kernel := by
      rw [h]
    have h1 := congrFun hkernel 1
    norm_num [markovianWitness, twoLagWitness, markovianKernel, twoLagKernel] at h1
  same_observation := by
    norm_num [lagZeroChannel, markovianWitness, twoLagWitness, markovianKernel, twoLagKernel]

/-- The lag-zero channel is not identifiable on the full model class. -/
theorem lagZero_not_identifiable :
    ¬ CompChemGenealogy.Core.IdentifiableOn lagZeroChannel Set.univ :=
  lagZeroCollision.not_identifiableOn

end CompChemGenealogy.Theories.FDT
