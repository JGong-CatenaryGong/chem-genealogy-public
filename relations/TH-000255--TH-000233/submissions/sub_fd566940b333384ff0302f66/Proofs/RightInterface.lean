/-
# Interface copy of TH-000233 (version 1) — right
Source theory: Structural Identifiability of an Ordered Two-Exponential Fluorescence Decay / 有序双指数荧光衰减的结构可识别性
Accepted submission: `sub_84106e02e7c98d2c9b01c2e3`; repo path: `theories/TH-000233/v1/submissions/sub_84106e02e7c98d2c9b01c2e3`; repo commit: `cec543718aef0ac739523c0bb7ca10f6e03af0fe`.
This file copies the endpoint's accepted declarations verbatim (names, signatures, modifiers and proofs unchanged);
only module imports are regrouped so that the copy is self-contained and no endpoint declaration is altered.
-/


import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Basic

/-! ### Copied verbatim from `Definitions.lean` -/


/-!
# Structural identifiability of an ordered two-exponential fluorescence decay:
definitions (TH-000233, DECAYID)

The ideal time-resolved fluorescence trace is modelled as the sum of two real
exponentials,
$$I(t) = a_f e^{-\lambda_f t} + a_s e^{-\lambda_s t}, \qquad t \ge 0,$$
with positive amplitudes and ordered positive rates `\lambda_f > \lambda_s > 0`.
The record `TwoExp` stores the ordered parameters `(a_f, a_s, \lambda_f, \lambda_s)`;
`trace` is the ideal noiseless signal; `Admissible` collects the positivity and
strict ordering hypotheses; `slowEnvelope` is the scaled signal
`e^{\lambda_s t} I(t)` whose limit identifies the slow amplitude; and
`fastResidual` is the residual after subtracting the slow component.

The physical intensity convention reuses the shared kernel record
`ChemLean.Kernel.QuantityConvention`.  Time is measured in seconds, rates in
inverse seconds, and the ideal intensity in arbitrary intensity units; no
thermodynamic standard state is used.
-/

namespace DECAYID

open Filter
open scoped Topology

noncomputable section

/-- Ordered parameters of a two-exponential decay: fast amplitude `af`, slow
amplitude `as`, fast rate `lf`, and slow rate `ls`. -/
@[ext]
structure TwoExp where
  af : ℝ
  as : ℝ
  lf : ℝ
  ls : ℝ

/-- Unit and reference-state convention for the ideal fluorescence signal `I(t)`.
It reuses the shared kernel `QuantityConvention` record. -/
def intensityConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "I(t)"
  unit := "arbitrary intensity units"
  reference := "t = 0 at excitation; ideal noiseless delta-pulse response"

/-- The ideal two-exponential trace
`I(t) = af * exp(-lf * t) + as * exp(-ls * t)` for `t >= 0`. -/
def trace (p : TwoExp) (t : ℝ) : ℝ :=
  p.af * Real.exp (-(p.lf * t)) + p.as * Real.exp (-(p.ls * t))

/-- The parameter domain of the card: positive amplitudes and strictly ordered
positive rates `lf > ls > 0`. -/
def Admissible (p : TwoExp) : Prop :=
  0 < p.af ∧ 0 < p.as ∧ 0 < p.ls ∧ p.ls < p.lf

/-- The slow-envelope signal `exp(ls * t) * I(t)`. -/
def slowEnvelope (p : TwoExp) (t : ℝ) : ℝ :=
  Real.exp (p.ls * t) * trace p t

/-- The residual obtained after subtracting the slow component. -/
def fastResidual (p : TwoExp) (t : ℝ) : ℝ :=
  trace p t - p.as * Real.exp (-(p.ls * t))

/-- The ordered parameter tuple `(af, as, lf, ls)` singled out by the card. -/
def paramTuple (p : TwoExp) : ℝ × ℝ × ℝ × ℝ :=
  (p.af, p.as, p.lf, p.ls)

end

end DECAYID

/-! ### Copied verbatim from `Statements.lean` -/


/-!
# Structural identifiability of an ordered two-exponential fluorescence decay:
theorems (TH-000233, DECAYID)

This file proves the ideal identifiability statements of the card.

* `slow_amplitude_limit`: `e^{ls t} I(t) -> as` as `t -> +infinity`.
* `log_derivative_limit`: `-I'(t)/I(t) -> ls` as `t -> +infinity`.
* `slow_rate_eq` and `slow_amplitude_eq`: two admissible representations with
  the same full trace have the same slow rate and slow amplitude.
* `fast_component_eq`: subtracting the identified slow component leaves equal
  fast components.
* `fast_params_eq` and `components_eq`: the fast amplitude and rate coincide.
* `main_uniqueness`: two admissible ordered representations of the same
  complete noiseless trace are identical.
* `paramTuple_eq`: the ordered parameter tuples are equal.

All statements concern the ideal mathematical trace only.  They do not assert
that the two components correspond to two chemical species.
-/

namespace DECAYID

open Filter
open scoped Topology

noncomputable section

lemma exp_shift_neg (a b t : ℝ) :
    Real.exp (a * t) * Real.exp (-(b * t)) = Real.exp ((a - b) * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma exp_neg_shift (a b t : ℝ) :
    Real.exp (-(a * t)) * Real.exp (b * t) = Real.exp (-((a - b) * t)) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma slowEnvelope_eq (p : TwoExp) (t : ℝ) :
    slowEnvelope p t = p.af * Real.exp (-((p.lf - p.ls) * t)) + p.as := by
  unfold slowEnvelope trace
  rw [mul_add]
  have h1 : Real.exp (p.ls * t) * (p.af * Real.exp (-(p.lf * t))) =
      p.af * Real.exp (-((p.lf - p.ls) * t)) := by
    rw [← mul_assoc, mul_comm (Real.exp (p.ls * t)) p.af, mul_assoc, exp_shift_neg]
    congr 2
    ring
  have h2 : Real.exp (p.ls * t) * (p.as * Real.exp (-(p.ls * t))) = p.as := by
    rw [← mul_assoc, mul_comm (Real.exp (p.ls * t)) p.as, mul_assoc, exp_shift_neg]
    simp
  rw [h1, h2]

lemma trace_pos (p : TwoExp) (hp : Admissible p) (t : ℝ) : 0 < trace p t := by
  unfold trace
  have hf : 0 < p.af * Real.exp (-(p.lf * t)) := mul_pos hp.1 (Real.exp_pos _)
  have hs : 0 < p.as * Real.exp (-(p.ls * t)) := mul_pos hp.2.1 (Real.exp_pos _)
  linarith

lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h

lemma tendsto_exp_pos_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (c * t)) atTop atTop := by
  have h : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  exact Real.tendsto_exp_atTop.comp h

lemma slow_amplitude_limit (p : TwoExp) (hp : Admissible p) :
    Tendsto (slowEnvelope p) atTop (𝓝 p.as) := by
  have hc : 0 < p.lf - p.ls := sub_pos.mpr hp.2.2.2
  have hExp : Tendsto (fun t : ℝ => Real.exp (-((p.lf - p.ls) * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hc
  have hcoef : Tendsto (fun t : ℝ => p.af * Real.exp (-((p.lf - p.ls) * t))) atTop (𝓝 0) := by
    simpa using hExp.const_mul p.af
  have hsum : Tendsto (fun t : ℝ => p.af * Real.exp (-((p.lf - p.ls) * t)) + p.as) atTop (𝓝 p.as) := by
    simpa only [zero_add] using hcoef.add_const p.as
  exact hsum.congr (fun t => (slowEnvelope_eq p t).symm)

lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(a * s))) (-(a * Real.exp (-(a * t)))) t := by
  have hlin : HasDerivAt (fun s : ℝ => -(a * s)) (-a) t := by
    have h : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    simpa [Pi.neg_def] using h.neg
  have h := (Real.hasDerivAt_exp (-(a * t))).comp t hlin
  convert h using 1
  · rfl
  · ring

lemma hasDerivAt_trace (p : TwoExp) (t : ℝ) :
    HasDerivAt (trace p)
      (-(p.af * p.lf * Real.exp (-(p.lf * t)) + p.as * p.ls * Real.exp (-(p.ls * t)))) t := by
  have h1 := (hasDerivAt_exp_neg_mul p.lf t).const_mul p.af
  have h2 := (hasDerivAt_exp_neg_mul p.ls t).const_mul p.as
  have hsum := h1.add h2
  have hsum' : HasDerivAt (trace p)
      (-(p.af * p.lf * Real.exp (-(p.lf * t)) + p.as * p.ls * Real.exp (-(p.ls * t)))) t := by
    convert hsum using 1
    · ext s
      simp [trace]
    · ring
  exact hsum'

lemma deriv_trace (p : TwoExp) (t : ℝ) :
    deriv (trace p) t =
      -(p.af * p.lf * Real.exp (-(p.lf * t)) + p.as * p.ls * Real.exp (-(p.ls * t))) :=
  (hasDerivAt_trace p t).deriv

lemma log_derivative_eq (p : TwoExp) (hp : Admissible p) (t : ℝ) :
    - deriv (trace p) t / trace p t =
      (p.af * p.lf * Real.exp (-((p.lf - p.ls) * t)) + p.as * p.ls) /
        slowEnvelope p t := by
  have htr : trace p t ≠ 0 := (trace_pos p hp t).ne'
  have hE : Real.exp (p.ls * t) ≠ 0 := (Real.exp_pos _).ne'
  have hslow : slowEnvelope p t ≠ 0 := by
    unfold slowEnvelope
    exact mul_ne_zero hE htr
  rw [deriv_trace, neg_neg]
  rw [div_eq_div_iff htr hslow]
  rw [slowEnvelope]
  have h1 : Real.exp (-(p.lf * t)) * Real.exp (p.ls * t) =
      Real.exp (-((p.lf - p.ls) * t)) := exp_neg_shift p.lf p.ls t
  have h2 : Real.exp (-(p.ls * t)) * Real.exp (p.ls * t) = 1 := by
    have := exp_neg_shift p.ls p.ls t
    simpa using this
  have ht1 : (p.af * p.lf * Real.exp (-(p.lf * t))) * Real.exp (p.ls * t) =
      p.af * p.lf * Real.exp (-((p.lf - p.ls) * t)) := by
    rw [mul_assoc, h1]
  have ht2 : (p.as * p.ls * Real.exp (-(p.ls * t))) * Real.exp (p.ls * t) =
      p.as * p.ls := by
    rw [mul_assoc, h2, mul_one]
  rw [← mul_assoc]
  rw [add_mul, ht1, ht2]

lemma log_derivative_limit (p : TwoExp) (hp : Admissible p) :
    Tendsto (fun t : ℝ => - deriv (trace p) t / trace p t) atTop (𝓝 p.ls) := by
  have hden := slow_amplitude_limit p hp
  have hc : 0 < p.lf - p.ls := sub_pos.mpr hp.2.2.2
  have hExp : Tendsto (fun t : ℝ => Real.exp (-((p.lf - p.ls) * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hc
  have hterm : Tendsto (fun t : ℝ => p.af * p.lf * Real.exp (-((p.lf - p.ls) * t))) atTop (𝓝 0) := by
    have h := hExp.const_mul (p.af * p.lf)
    simpa [mul_assoc] using h
  have hnum : Tendsto (fun t : ℝ =>
      p.af * p.lf * Real.exp (-((p.lf - p.ls) * t)) + p.as * p.ls) atTop (𝓝 (p.as * p.ls)) := by
    simpa using hterm.add_const (p.as * p.ls)
  have hquot := hnum.div hden (by exact (ne_of_gt hp.2.1))
  have hlim : Tendsto (fun t : ℝ =>
      (p.af * p.lf * Real.exp (-((p.lf - p.ls) * t)) + p.as * p.ls) / slowEnvelope p t)
      atTop (𝓝 p.ls) := by
    have heq : (p.as * p.ls) / p.as = p.ls := by
      field_simp [(ne_of_gt hp.2.1)]
    rw [heq] at hquot
    exact hquot
  exact hlim.congr' (Eventually.of_forall (fun t => (log_derivative_eq p hp t).symm))


lemma not_trace_eq_of_ls_lt {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (hlt : p.ls < q.ls) : ¬ ∀ t : ℝ, 0 ≤ t → trace p t = trace q t := by
  intro h
  have hc : 0 < q.ls - p.ls := sub_pos.mpr hlt
  have hT : Tendsto (fun t : ℝ => p.as * Real.exp ((q.ls - p.ls) * t)) atTop atTop := by
    have hbase : Tendsto (fun t : ℝ => Real.exp ((q.ls - p.ls) * t)) atTop atTop :=
      tendsto_exp_pos_mul_atTop hc
    simpa using Filter.Tendsto.const_mul_atTop hp.2.1 hbase
  have hev := hT.eventually (Filter.eventually_gt_atTop (q.af + q.as))
  have ht0 : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
  rcases (hev.and ht0).exists with ⟨t, hgt, ht⟩
  have hp_bound : p.as * Real.exp (-(p.ls * t)) < trace p t := by
    unfold trace
    have hf : 0 < p.af * Real.exp (-(p.lf * t)) := mul_pos hp.1 (Real.exp_pos _)
    have hs : 0 < p.as * Real.exp (-(p.ls * t)) := mul_pos hp.2.1 (Real.exp_pos _)
    linarith
  have hq_bound : trace q t ≤ (q.af + q.as) * Real.exp (-(q.ls * t)) := by
    unfold trace
    have hle_f : Real.exp (-(q.lf * t)) ≤ Real.exp (-(q.ls * t)) := by
      apply Real.exp_le_exp.mpr
      have hle : q.ls * t ≤ q.lf * t :=
        mul_le_mul_of_nonneg_right (le_of_lt hq.2.2.2) ht
      linarith
    have hf : q.af * Real.exp (-(q.lf * t)) ≤ q.af * Real.exp (-(q.ls * t)) :=
      mul_le_mul_of_nonneg_left hle_f (le_of_lt hq.1)
    calc
      q.af * Real.exp (-(q.lf * t)) + q.as * Real.exp (-(q.ls * t))
          ≤ q.af * Real.exp (-(q.ls * t)) + q.as * Real.exp (-(q.ls * t)) := by linarith
      _ = (q.af + q.as) * Real.exp (-(q.ls * t)) := by ring
  have hratio : (q.af + q.as) * Real.exp (-(q.ls * t)) <
      p.as * Real.exp (-(p.ls * t)) := by
    have hmul := mul_lt_mul_of_pos_right hgt (Real.exp_pos (-(q.ls * t)))
    have hsimp : p.as * Real.exp ((q.ls - p.ls) * t) * Real.exp (-(q.ls * t)) =
        p.as * Real.exp (-(p.ls * t)) := by
      rw [mul_assoc, ← Real.exp_add]
      have hexp : (q.ls - p.ls) * t + -(q.ls * t) = -(p.ls * t) := by ring
      rw [hexp]
    rwa [hsimp] at hmul
  have heq := h t ht
  linarith

lemma slow_rate_eq {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (h : ∀ t : ℝ, 0 ≤ t → trace p t = trace q t) : p.ls = q.ls := by
  rcases lt_trichotomy p.ls q.ls with hlt | heq | hgt
  · exact False.elim (not_trace_eq_of_ls_lt hp hq hlt h)
  · exact heq
  · exact False.elim (not_trace_eq_of_ls_lt hq hp hgt (fun t ht => (h t ht).symm))

lemma slow_amplitude_eq {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (h : ∀ t : ℝ, 0 ≤ t → trace p t = trace q t) : p.as = q.as := by
  have hls := slow_rate_eq hp hq h
  have hp_lim := slow_amplitude_limit p hp
  have hq_lim := slow_amplitude_limit q hq
  have heq : slowEnvelope p =ᶠ[atTop] slowEnvelope q := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold slowEnvelope
    have hexp : Real.exp (p.ls * t) = Real.exp (q.ls * t) := by rw [hls]
    rw [hexp, h t ht]
  have hp_lim' : Tendsto (slowEnvelope q) atTop (𝓝 p.as) := hp_lim.congr' heq
  exact tendsto_nhds_unique hp_lim' hq_lim

lemma fast_component_eq {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (h : ∀ t : ℝ, 0 ≤ t → trace p t = trace q t) :
    ∀ t : ℝ, 0 ≤ t →
      p.af * Real.exp (-(p.lf * t)) = q.af * Real.exp (-(q.lf * t)) := by
  have hls := slow_rate_eq hp hq h
  have has := slow_amplitude_eq hp hq h
  intro t ht
  have hh := h t ht
  unfold trace at hh
  rw [hls, has] at hh
  linarith

lemma fast_params_eq {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (h : ∀ t : ℝ, 0 ≤ t → trace p t = trace q t) :
    p.af = q.af ∧ p.lf = q.lf := by
  have hres := fast_component_eq hp hq h
  have haf : p.af = q.af := by
    have h0 := hres 0 (le_refl 0)
    simpa using h0
  have hlf : p.lf = q.lf := by
    have h1 := hres 1 (by norm_num)
    have h1' : p.af * Real.exp (-p.lf) = q.af * Real.exp (-q.lf) := by
      simpa using h1
    rw [haf] at h1'
    have hexp : Real.exp (-p.lf) = Real.exp (-q.lf) :=
      mul_left_cancel₀ (ne_of_gt hq.1) h1'
    have hneg : -p.lf = -q.lf := Real.exp_injective hexp
    linarith
  exact ⟨haf, hlf⟩

theorem components_eq {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (h : ∀ t : ℝ, 0 ≤ t → trace p t = trace q t) :
    p.af = q.af ∧ p.as = q.as ∧ p.lf = q.lf ∧ p.ls = q.ls := by
  have hfast := fast_params_eq hp hq h
  have has := slow_amplitude_eq hp hq h
  have hls := slow_rate_eq hp hq h
  exact ⟨hfast.1, has, hfast.2, hls⟩

theorem main_uniqueness {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (h : ∀ t : ℝ, 0 ≤ t → trace p t = trace q t) : p = q := by
  have hcomp := components_eq hp hq h
  rcases p with ⟨paf, pas, plf, pls⟩
  rcases q with ⟨qaf, qas, qlf, qls⟩
  simp only [TwoExp.mk.injEq]
  exact hcomp

theorem paramTuple_eq {p q : TwoExp} (hp : Admissible p) (hq : Admissible q)
    (h : ∀ t : ℝ, 0 ≤ t → trace p t = trace q t) : paramTuple p = paramTuple q := by
  rw [main_uniqueness hp hq h]



end
end DECAYID

/-! ### Copied verbatim from `Proofs/Witness.lean` -/


/-!
# Concrete witnesses for the ordered two-exponential identifiability theory
(TH-000233, DECAYID)

The card's parameter domain is satisfiable.  `witness` is an admissible
two-exponential representation; `witnessAlt` differs only in the fast rate and
provides a non-identity trace, showing that the fast rate is a genuine
parameter of the model.  `witness_main_instance` applies the main theorem to a
concrete admissible instance.
-/

namespace DECAYID

open Filter
open scoped Topology

noncomputable section

/-- An admissible two-exponential representation: amplitudes `2, 1` and rates
`3, 1`. -/
def witness : TwoExp := { af := 2, as := 1, lf := 3, ls := 1 }

/-- A second admissible representation with a different fast rate. -/
def witnessAlt : TwoExp := { af := 2, as := 1, lf := 4, ls := 1 }

theorem witness_admissible : Admissible witness := by
  norm_num [Admissible, witness]

theorem witness_alt_admissible : Admissible witnessAlt := by
  norm_num [Admissible, witnessAlt]

/-- A concrete instance of the main theorem: the hypotheses of
`DECAYID.main_uniqueness` hold and its conclusion is obtained. -/
theorem witness_main_instance :
    ∃ p q : TwoExp,
      Admissible p ∧ Admissible q ∧
        (∀ t : ℝ, 0 ≤ t → trace p t = trace q t) ∧ p = q := by
  refine ⟨witness, witness, witness_admissible, witness_admissible, ?_, ?_⟩
  · intro t ht
    rfl
  · exact main_uniqueness witness_admissible witness_admissible (fun _ _ => rfl)

/-- The fast rate is a genuine parameter: the two admissible representations
`witness` and `witnessAlt` have different traces at `t = 1`. -/
theorem witness_fast_rate_visible :
    trace witness 1 ≠ trace witnessAlt 1 := by
  have hlt : Real.exp (-4 : ℝ) < Real.exp (-3 : ℝ) := by
    rw [Real.exp_lt_exp]
    norm_num
  simp [trace, witness, witnessAlt]

end

end DECAYID

