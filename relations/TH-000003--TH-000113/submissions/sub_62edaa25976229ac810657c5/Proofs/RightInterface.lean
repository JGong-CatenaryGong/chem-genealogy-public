/-
  Proofs/RightInterface.lean -- 右方接口副本 / interface copy for the RIGHT theory
  theory_no: TH-000113   version: 3
  submission_id: sub_a95cf7b1566dca19559aeb68
  primary_declaration: STAB.stable_responses
  kernel_release: kernel-1.0.0 (leanprover/lean4:v4.36.0)

  verbatim union of the right formalization's Definitions.lean, Statements.lean,
  Proofs/Example.lean and Proofs/Fluctuation.lean (namespace `STAB`; declaration
  names and signatures unchanged). Only the top-level `import` lines were hoisted
  and duplicate module imports removed. No declaration body was altered.
  右方接口副本：`STAB` 命名空间的全部定义、陈述与证明按原样复制。
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Basic

namespace STAB
open ChemLean.Kernel
noncomputable def cv (z : ThermoState) (S : ℝ → ℝ → ℝ) : ℝ :=
  z.T * deriv (fun t => S t z.V) z.T

noncomputable def kappa (z : ThermoState) (vol : ℝ → ℝ → ℝ) : ℝ :=
  -deriv (vol z.T) z.P / z.V

noncomputable def alpha (z : ThermoState) (vol : ℝ → ℝ → ℝ) : ℝ :=
  deriv (fun t => vol t z.P) z.T / z.V

end STAB

namespace STAB
open ChemLean.Kernel Filter
open scoped Topology

theorem stable_responses (z : ThermoState) (F S vol : ℝ → ℝ → ℝ)
    (fTT fVV cp : ℝ)
    (_thermal_smooth : ∀ᶠ t in 𝓝 z.T, DifferentiableAt ℝ (fun u => F u z.V) t)
    (_volume_smooth : ∀ᶠ v in 𝓝 z.V, DifferentiableAt ℝ (F z.T) v)
    (thermal_curv : HasDerivAt (deriv (fun t => F t z.V)) fTT z.T)
    (volume_curv : HasDerivAt (deriv (F z.T)) fVV z.V)
    (concave : fTT < 0) (convex : 0 < fVV)
    (entropy_law : (fun t => S t z.V) =ᶠ[𝓝 z.T] (fun t => -deriv (fun u => F u z.V) t))
    (state_vol : vol z.T z.P = z.V)
    (pressure_law : (fun p => deriv (F z.T) (vol z.T p)) =ᶠ[𝓝 z.P] (fun p => -p))
    (inverse_smooth : DifferentiableAt ℝ (vol z.T) z.P)
    (_expansion_smooth : DifferentiableAt ℝ (fun t => vol t z.P) z.T)
    (identity : cp - cv z S = z.T * z.V * (alpha z vol)^2 / kappa z vol) :
    0 < cv z S ∧ 0 < kappa z vol ∧ cv z S ≤ cp ∧
      (cp = cv z S ↔ alpha z vol = 0) := by
  have s' := thermal_curv.neg.congr_of_eventuallyEq entropy_law
  have cpos : 0 < cv z S := by
    unfold cv
    rw [s'.deriv]
    exact mul_pos z.T_pos (neg_pos.mpr concave)
  have houter : HasDerivAt (deriv (F z.T)) fVV (vol z.T z.P) := state_vol.symm ▸ volume_curv
  have hneg : HasDerivAt (fun p : ℝ => -p) (-1) z.P := (hasDerivAt_id z.P).neg
  have hprod : fVV * deriv (vol z.T) z.P = -1 :=
    (houter.comp z.P inverse_smooth.hasDerivAt).unique (hneg.congr_of_eventuallyEq pressure_law)
  have dp : deriv (vol z.T) z.P < 0 := by
    by_contra! hn
    linarith [mul_nonneg convex.le hn]
  have kpos : 0 < kappa z vol := div_pos (neg_pos.mpr dp) z.V_pos
  have pref := mul_pos z.T_pos z.V_pos
  have order : cv z S ≤ cp := by
    have h := div_nonneg (mul_nonneg pref.le (sq_nonneg (alpha z vol))) kpos.le
    linarith
  refine ⟨cpos, kpos, order, ?_⟩
  constructor
  · intro h
    by_contra ha
    have hpos := div_pos (mul_pos pref (sq_pos_of_ne_zero ha)) kpos
    linarith
  · intro h
    rw [h] at identity
    simpa [sub_eq_zero] using identity

end STAB

namespace STAB
open ChemLean.Kernel Filter
open scoped Topology

theorem negative_expansion_example :
    ∃ (z : ThermoState) (S vol : ℝ → ℝ → ℝ) (cp : ℝ),
      alpha z vol = -1 ∧ kappa z vol = 1 ∧ cv z S = 1 ∧ cp = 2 ∧ cv z S < cp := by
  let z : ThermoState := {
    T := 1, V := 1, P := 1, U := 0, H := 1, S := 1, A := -1, G := 0
    T_pos := by norm_num
    P_pos := by norm_num
    V_pos := by norm_num }
  let F : ℝ → ℝ → ℝ := fun t v => (v*v - t*t)/2 + t*v - 3*v - t + 2
  let S : ℝ → ℝ → ℝ := fun t v => t-v+1
  let vol : ℝ → ℝ → ℝ := fun t p => 3-t-p
  have dh (x : ℝ) : HasDerivAt (fun y : ℝ => y*y/2) x x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 using 1 <;> simp
  have ht (t : ℝ) : HasDerivAt (fun y => F y z.V) (-t) t := by
    convert (dh t).neg.add_const (-(1/2 : ℝ)) using 1
    ext x
    dsimp [F, z]
    ring
  have hv (v : ℝ) : HasDerivAt (F z.T) (v-2) v := by
    convert (((dh v).sub ((hasDerivAt_id v).const_mul 2)).add_const (1/2 : ℝ)) using 1 <;>
      first | (ext x; dsimp [F, z]; ring) | simp
  have dth : deriv (fun y => F y z.V) = fun t => -t := funext (fun t => (ht t).deriv)
  have dvo : deriv (F z.T) = fun v => v-2 := funext (fun v => (hv v).deriv)
  have sp : HasDerivAt (fun t => S t z.V) 1 z.T :=
    ((hasDerivAt_id z.T).sub_const z.V).add_const 1
  have vp : HasDerivAt (vol z.T) (-1) z.P :=
    HasDerivAt.const_sub (3-z.T) (hasDerivAt_id z.P)
  have vt : HasDerivAt (fun t => vol t z.P) (-1) z.T :=
    (HasDerivAt.const_sub 3 (hasDerivAt_id z.T)).sub_const z.P
  have hc : cv z S = 1 := by rw [cv, sp.deriv]; norm_num [z]
  have hk : kappa z vol = 1 := by rw [kappa, vp.deriv]; norm_num [z]
  have ha : alpha z vol = -1 := by rw [alpha, vt.deriv]; norm_num [z]
  have h := stable_responses z F S vol (-1) 1 2
    (Eventually.of_forall fun t => (ht t).differentiableAt)
    (Eventually.of_forall fun v => (hv v).differentiableAt)
    (by rw [dth]; exact (hasDerivAt_id z.T).neg)
    (by rw [dvo]; exact (hasDerivAt_id z.V).sub_const 2)
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun t => by rw [dth]; dsimp [S, z]; ring)
    (by norm_num [vol,z])
    (Eventually.of_forall fun p => by rw [dvo]; dsimp [vol,z]; ring)
    vp.differentiableAt vt.differentiableAt (by rw [hc, hk, ha]; norm_num [z])
  refine ⟨z, S, vol, 2, ha, hk, hc, rfl, lt_of_le_of_ne h.2.2.1 ?_⟩
  intro he
  have hz := h.2.2.2.mp he.symm
  linarith

end STAB

namespace STAB

theorem strict_fluctuations {X : Type*} [NormedAddCommGroup X]
    (Φ : X → ℝ) (admissible : Set X)
    (hbound : ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x ∈ admissible,
      ‖x‖ < r → c * ‖x‖ ^ 2 ≤ Φ x - Φ 0) :
    ∃ r > (0 : ℝ), ∀ x ∈ admissible, x ≠ 0 → ‖x‖ < r → Φ 0 < Φ x := by
  obtain ⟨r, hr, c, hc, hb⟩ := hbound
  refine ⟨r, hr, ?_⟩
  intro x hx hne hsmall
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hne) 2))
    (hb x hx hsmall))

theorem flat_potential :
    let Φ : ℝ → ℝ := fun _ => 0
    deriv (deriv Φ) 0 = 0 ∧
      ∀ r : ℝ, 0 < r → ∃ x : ℝ, x ≠ 0 ∧ ‖x‖ < r ∧ Φ x = Φ 0 := by
  dsimp only
  constructor
  · simp
  · intro r hr
    have hpos : 0 < r / 2 := half_pos hr
    exact ⟨r / 2, ne_of_gt hpos, by rw [Real.norm_eq_abs, abs_of_pos hpos]; exact half_lt_self hr, rfl⟩

noncomputable def energyVariation (fTT fTV fVV ds dv : ℝ) : ℝ :=
  -(ds + fTV * dv) ^ 2 / fTT + fVV * dv ^ 2

theorem variation_pos_iff (fTT fTV fVV : ℝ) :
    (∀ ds dv, ds ≠ 0 ∨ dv ≠ 0 → 0 < energyVariation fTT fTV fVV ds dv) ↔
      fTT < 0 ∧ 0 < fVV := by
  constructor
  · intro h
    have hthermal := h 1 0 (Or.inl one_ne_zero)
    have hmechanical := h (-fTV) 1 (Or.inr one_ne_zero)
    refine ⟨?_, by simpa [energyVariation] using hmechanical⟩
    have hratio : 0 < (-1 : ℝ) / fTT := by simpa [energyVariation] using hthermal
    exact (div_pos_iff.mp hratio).resolve_left (fun hp => (by norm_num : ¬(0 < (-1 : ℝ))) hp.1) |>.2
  · rintro ⟨ht, hv⟩ ds dv hn
    by_cases hz : dv = 0
    · subst dv
      have hs := hn.resolve_right (fun h => h rfl)
      simpa [energyVariation] using div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero hs)) ht
    · exact add_pos_of_nonneg_of_pos
        (div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) ht.le)
        (mul_pos hv (sq_pos_of_ne_zero hz))

end STAB
