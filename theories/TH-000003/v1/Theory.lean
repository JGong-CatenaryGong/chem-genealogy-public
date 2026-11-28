/-
  M1 formal core for Eyring transition-state theory.

  The continuous rate uses `Real.exp` and real-valued thermodynamic
  parameters.  The card `audit/theory-cards/Eyring.json` records the standard
  state, the kappa convention, and the source locators.  No `kappa = 1`
  assumption is built into the general rate.

  The M1 additions are exact and deliberately narrow:

  * strict barrier monotonicity, not only the non-strict comparison;
  * the ideal/corrected relation `k = kappa * k_ideal`;
  * an explicit `(kappa, DeltaG_dagger)` non-identifiability witness on the
    physically admissible positive-barrier domain: halving `kappa` and lowering
    the barrier by `k_B*T*log 2` leaves the rate exactly unchanged whenever the
    original barrier exceeds `k_B*T*log 2`, so the compensated barrier is still
    strictly positive.  The algebraic compensation identity is unrestricted,
    but it is used as a physical non-identifiability claim only on that
    positive-barrier subdomain.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import CompChemGenealogy.Core.Channel
import CompChemGenealogy.Core.Decoder

namespace CompChemGenealogy.Theories.Eyring

open CompChemGenealogy.Core

/-- Real-valued Eyring parameters.  `kappa` is the transmission coefficient;
`kB` and `h` are the Boltzmann and Planck constants in a declared unit system. -/
structure Params where
  dG : ℝ
  T : ℝ
  kappa : ℝ
  kB : ℝ
  h : ℝ
  T_pos : 0 < T
  kappa_pos : 0 < kappa
  kB_pos : 0 < kB
  h_pos : 0 < h

/-- Universal frequency factor `k_B T / h`. -/
noncomputable def prefactor (p : Params) : ℝ := p.kB * p.T / p.h

theorem prefactor_pos (p : Params) : 0 < prefactor p := by
  unfold prefactor
  exact div_pos (mul_pos p.kB_pos p.T_pos) p.h_pos

/-- Rate at an arbitrary barrier argument. -/
noncomputable def rateAt (p : Params) (dG : ℝ) : ℝ :=
  p.kappa * prefactor p * Real.exp (-(dG / (p.kB * p.T)))

/-- Ideal TST rate with `kappa = 1`. -/
noncomputable def idealRate (p : Params) : ℝ :=
  prefactor p * Real.exp (-(p.dG / (p.kB * p.T)))

/-- `k = kappa * (k_B T/h) * exp(-DeltaG_dagger/(k_B T))`. -/
noncomputable def rate (p : Params) : ℝ := rateAt p p.dG

theorem rate_pos (p : Params) : 0 < rate p := by
  unfold rate rateAt
  exact mul_pos (mul_pos p.kappa_pos (prefactor_pos p)) (Real.exp_pos _)

theorem rateAt_pos (p : Params) (dG : ℝ) : 0 < rateAt p dG := by
  unfold rateAt
  exact mul_pos (mul_pos p.kappa_pos (prefactor_pos p)) (Real.exp_pos _)

theorem rate_eq_kappa_mul_ideal (p : Params) :
    rate p = p.kappa * idealRate p := by
  unfold rate rateAt idealRate
  ring

/-- At fixed `T`, `kappa`, and constants, increasing the barrier cannot
increase the rate. -/
theorem rate_antitone (p : Params) (dG' : ℝ) (hdG : dG' ≤ p.dG) :
    rate p ≤ rateAt p dG' := by
  unfold rate rateAt
  have hden : 0 < p.kB * p.T := mul_pos p.kB_pos p.T_pos
  have hm : dG' / (p.kB * p.T) ≤ p.dG / (p.kB * p.T) :=
    div_le_div_of_nonneg_right hdG (le_of_lt hden)
  have harg : -(p.dG / (p.kB * p.T)) ≤ -(dG' / (p.kB * p.T)) :=
    neg_le_neg hm
  have hexp := Real.exp_le_exp.mpr harg
  have hpre : 0 ≤ p.kappa * prefactor p :=
    le_of_lt (mul_pos p.kappa_pos (prefactor_pos p))
  exact mul_le_mul_of_nonneg_left hexp hpre

/-- Strict barrier monotonicity: a strictly larger barrier gives a strictly
smaller rate at fixed `T`, `kappa`, and constants. -/
theorem rate_strictAnti (p : Params) (dG' : ℝ) (hdG : dG' < p.dG) :
    rate p < rateAt p dG' := by
  unfold rate rateAt
  have hden : 0 < p.kB * p.T := mul_pos p.kB_pos p.T_pos
  have hm : dG' / (p.kB * p.T) < p.dG / (p.kB * p.T) :=
    div_lt_div_of_pos_right hdG hden
  have harg : -(p.dG / (p.kB * p.T)) < -(dG' / (p.kB * p.T)) :=
    neg_lt_neg hm
  have hexp := Real.exp_lt_exp.mpr harg
  have hpre : 0 < p.kappa * prefactor p :=
    mul_pos p.kappa_pos (prefactor_pos p)
  exact mul_lt_mul_of_pos_left hexp hpre

/-- At zero barrier the rate is `kappa * (k_B T/h)`. -/
theorem rate_zero_barrier (p : Params) (h : p.dG = 0) :
    rate p = p.kappa * prefactor p := by
  unfold rate rateAt
  rw [h]
  simp [Real.exp_zero]

/-- Ideal TST is the `kappa = 1` special case. -/
def IsIdealTST (p : Params) : Prop := p.kappa = 1

theorem idealTST_is_ideal (p : Params) (h : IsIdealTST p) :
    rate p = idealRate p := by
  unfold rate rateAt idealRate
  rw [h]
  ring

/-- A concrete zero-barrier rate witness in reduced units. -/
theorem rate_witness :
    rate ⟨0, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩ = 1 := by
  norm_num [rate, rateAt, prefactor, Real.exp_zero]

/-! ## Explicit `(kappa, DeltaG_dagger)` non-identifiability

Fix `T`, `k_B`, and `h`.  The compensation map halves `kappa` and lowers the
barrier by `k_B*T*log 2`; the two rate factors cancel exactly.  Thus a rate
observation alone cannot separate `kappa` from `DeltaG_dagger`. -/

/-- Compensation map: `kappa -> kappa/2` and
`DeltaG_dagger -> DeltaG_dagger - k_B*T*log 2`. -/
noncomputable def halveKappaCompensate (p : Params) : Params where
  dG := p.dG - p.kB * p.T * Real.log 2
  T := p.T
  kappa := p.kappa / 2
  kB := p.kB
  h := p.h
  T_pos := p.T_pos
  kappa_pos := half_pos p.kappa_pos
  kB_pos := p.kB_pos
  h_pos := p.h_pos

/-- The compensation leaves the rate exactly unchanged. -/
theorem rate_halveKappaCompensate (p : Params) :
    rate (halveKappaCompensate p) = rate p := by
  unfold rate rateAt halveKappaCompensate prefactor
  have hden : p.kB * p.T ≠ 0 :=
    mul_ne_zero (ne_of_gt p.kB_pos) (ne_of_gt p.T_pos)
  have hdiv : (p.kB * p.T * Real.log 2) / (p.kB * p.T) = Real.log 2 := by
    rw [mul_comm (p.kB * p.T) (Real.log 2)]
    exact mul_div_cancel_right₀ (Real.log 2) hden
  have hexp : -((p.dG - p.kB * p.T * Real.log 2) / (p.kB * p.T)) =
      -(p.dG / (p.kB * p.T)) + Real.log 2 := by
    rw [sub_div, hdiv]
    ring
  rw [hexp, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The compensated parameter point is a distinct point. -/
theorem compensate_distinct (p : Params) : halveKappaCompensate p ≠ p := by
  intro h
  have hdG : (halveKappaCompensate p).dG = p.dG := congrArg Params.dG h
  unfold halveKappaCompensate at hdG
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < p.kB * p.T * Real.log 2 :=
    mul_pos (mul_pos p.kB_pos p.T_pos) hlog
  linarith

/-- The Eyring rate channel on the full parameter space. -/
noncomputable def rateChannel : ExactChannel Params ℝ where
  channelId := "eyring.rate"
  observe := rate

/-- The physical positive-barrier domain `DeltaG_dagger > 0`.  The card places
`DeltaG_dagger = 0` at the barrierless endpoint and negative values outside the
barrier interpretation. -/
def PositiveBarrier (p : Params) : Prop := 0 < p.dG

/-- Compensation domain: the original barrier exceeds `k_B*T*log 2`, so both
the original and the compensated barrier are strictly positive. -/
def CompensationDomain (p : Params) : Prop := p.kB * p.T * Real.log 2 < p.dG

theorem compensationDomain_positive (p : Params) (h : CompensationDomain p) :
    0 < p.dG := by
  have hlog : 0 < p.kB * p.T * Real.log 2 :=
    mul_pos (mul_pos p.kB_pos p.T_pos) (Real.log_pos (by norm_num))
  unfold CompensationDomain at h
  linarith

theorem compensated_positive (p : Params) (h : CompensationDomain p) :
    0 < (halveKappaCompensate p).dG := by
  unfold CompensationDomain at h
  unfold halveKappaCompensate
  linarith

/-- On the positive-barrier domain, every point in the compensation domain has
a distinct partner with the same rate.  Both the point and its partner have
strictly positive `DeltaG_dagger`, so this is a physical non-identifiability
collision, not an algebraic accident outside the barrier interpretation. -/
noncomputable def rateChannelCollision (p : Params) (h : CompensationDomain p) :
    Collision rateChannel {q | PositiveBarrier q} where
  left := halveKappaCompensate p
  right := p
  left_mem := compensated_positive p h
  right_mem := compensationDomain_positive p h
  distinct := compensate_distinct p
  same_observation := rate_halveKappaCompensate p

/-- The rate channel is not identifiable on the positive-barrier domain,
witnessed by the compensation collision. -/
theorem rate_not_identifiableOn (p : Params) (h : CompensationDomain p) :
    ¬ IdentifiableOn rateChannel {q | PositiveBarrier q} :=
  (rateChannelCollision p h).not_identifiableOn

/-- A concrete positive-barrier rate collision in reduced units:
`(kappa, DeltaG_dagger) = (1, 1)` and `(1/2, 1 - log 2)` give the same rate.
Both barriers are strictly positive. -/
theorem rate_nonidentifiable_witness :
    rate ⟨1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩ =
      rate ⟨1 - Real.log 2, 1, 1 / 2, 1, 1,
        by norm_num, by norm_num, by norm_num, by norm_num⟩ := by
  have h := rate_halveKappaCompensate
    ⟨1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  simpa [halveKappaCompensate] using h.symm

/-- The concrete witness lies in the positive-barrier domain. -/
theorem rate_nonidentifiable_witness_admissible :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 - Real.log 2 := by
  constructor
  · norm_num
  · have h : Real.log 2 < 1 := by
      have h' := Real.log_lt_sub_one_of_pos
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      norm_num at h'
      exact h'
    linarith

end CompChemGenealogy.Theories.Eyring
