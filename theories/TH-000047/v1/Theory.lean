import Definitions
import Statements
import Proofs

/-!
# Mark–Houwink equation (TH-000047)

## What the Theory Card says

For a specified polymer–solvent–temperature system, the intrinsic viscosity and
the viscosity-average molecular weight are related by a power law

$$[\eta] = K\,M_v^{\,a},$$

whose exponent $a$ and coefficient $K$ depend on the system and on the
temperature.

## What is proved here

The equation is formalized as the predicate `holds` on the data of a `World`
(`Definitions.lean`). Whether a given real system obeys it is an empirical
question that no derivation from the Theory Card can settle, because the card
lists no premises; see `report.json`. This module proves exactly the statements
frozen in `Statements.lean`:

| statement | content |
| --- | --- |
| `main` | $[\eta] = K M_v^{a}$ holds $\iff$ $K > 0$ and $\ln[\eta] = \ln K + a \ln M_v$ |
| `constantsUnique` | the constants of a specified system are unique |
| `twoPoint` | two samples with $M_{v,1} \neq M_{v,2}$ determine $a$ and $K$ |
| `inverse` | for $a \neq 0$, $M_v = ([\eta]/K)^{1/a}$ |
| `monotonicity` | increasing $\iff a > 0$, decreasing $\iff a < 0$, constant $\iff a = 0$ |
| `consistent` | the statement is satisfiable; constants may vary with solvent and temperature |
| `empirical` | the statement is not a tautology |
| `allSystems` | the equation in every system at once |
| `constantsAsFunctions` | the constants are unique as functions of the system |

Each main theorem is accompanied by a non-emptiness check (`_nonempty`: its
hypotheses are satisfied by concrete data) and, where a hypothesis can be
dropped, by an essentiality check (`_essential`: the statement fails without
it). Concrete numerical instances (`_instance`) evaluate the statements on
numbers without reference to the main proofs.

## Reading guide

Intrinsic viscosity is positive and the molecular weight is positive; these are
properties of the physical quantities, not premises of the law. With them, the
equation forces $K > 0$ (`K_pos_of_holds`), which is why the log–log form needs
the positivity conjunct: the logarithm does not see the sign of $K$.
-/

namespace MarkHouwink

/-! ### Positivity of the constant -/

/-- A system obeying the Mark–Houwink equation has $K = [\eta] > 0$ at $M_v = 1$. -/
theorem K_pos_of_holds {w : World} {s : System} (h : holds w s) : 0 < w.K s := by
  have h1 := h (Proofs.sample 1 Real.zero_lt_one)
  rw [Proofs.sample_Mv, Real.one_rpow, mul_one] at h1
  rw [← h1]
  exact w.eta_pos s _

/-! ### S1: the equation in log–log form -/

/-- **S1.** For a specified system, the Mark–Houwink equation holds for every
sample if and only if $K > 0$ and $\ln[\eta] = \ln K + a\,\ln M_v$ holds for
every sample. -/
theorem holds_iff_logLinear (w : World) (s : System) :
    holds w s ↔ 0 < w.K s ∧ logLinear w s := by
  constructor
  · intro h
    refine ⟨K_pos_of_holds h, fun x => ?_⟩
    rw [h x]
    exact Proofs.log_mul_rpow (K_pos_of_holds h) x.Mv_pos _
  · rintro ⟨hk, hl⟩ x
    rw [← Real.exp_log (w.eta_pos s x), hl x, Proofs.exp_log_add_rpow hk x.Mv_pos _]

theorem main : Statements.main := fun _ _ => holds_iff_logLinear _ _

/-- A world with $K = 3$ and $a = 2$ in every system. -/
noncomputable def W : World := Proofs.ideal (fun _ => 3) (fun _ => 2) (fun _ => by norm_num)

theorem W_eta (s : System) (x : Sample) : W.eta s x = 3 * x.Mv ^ (2 : ℝ) := rfl

theorem W_K (s : System) : W.K s = 3 := rfl

theorem W_a (s : System) : W.a s = 2 := rfl

theorem W_holds (s : System) : holds W s := Proofs.ideal_holds _ _ _ s

/-- Non-emptiness for S1: a world and a system for which both sides of the
equivalence are true, with $K = 3$ and $a = 2$. -/
theorem holds_iff_logLinear_nonempty :
    ∃ w : World, ∃ s : System, holds w s ∧ 0 < w.K s ∧ logLinear w s := by
  refine ⟨W, ⟨0, 0, 0⟩, W_holds _, ⟨by rw [W_K]; norm_num, fun x => ?_⟩⟩
  rw [W_eta, W_K, W_a]
  exact Proofs.log_mul_rpow (by norm_num) x.Mv_pos 2

/-- A concrete instance of S1 at $M_v = 4$: $[\eta] = 3 \cdot 4^2 = 48$ and
$\ln 48 = \ln 3 + 2\ln 4$, checked by the product and power rules for $\ln$
alone. -/
theorem logLinear_instance : Real.log 48 = Real.log 3 + 2 * Real.log 4 := by
  rw [show (48 : ℝ) = 3 * 4 ^ 2 by norm_num,
    Real.log_mul (by norm_num) (pow_ne_zero 2 (by norm_num)), Real.log_pow, Nat.cast_ofNat]

theorem negK_logLinear (s : System) : logLinear Proofs.negK s := by
  intro x
  rw [Proofs.negK_eta, Proofs.negK_K, Proofs.negK_a,
    Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos x.Mv_pos 2)),
    Real.log_rpow x.Mv_pos 2, Real.log_neg_eq_log]

theorem negK_not_holds (s : System) : ¬ holds Proofs.negK s := by
  intro h
  have h1 := h (Proofs.sample 1 Real.zero_lt_one)
  rw [Proofs.negK_eta, Proofs.negK_K, Proofs.negK_a, Proofs.sample_Mv] at h1
  norm_num at h1

/-- Essentiality for S1: the positivity conjunct cannot be dropped. In the
world `negK` the log–log form holds while the equation fails, since $K = -3$. -/
theorem holds_iff_bare_logLinear_false :
    ¬ ∀ (w : World) (s : System), holds w s ↔ logLinear w s := by
  intro h
  have h1 := h Proofs.negK ⟨0, 0, 0⟩
  exact negK_not_holds _ (h1.2 (negK_logLinear _))

/-! ### S2: uniqueness of the constants -/

/-- **S2.** If a specified system obeys the Mark–Houwink equation, then any
constants that also satisfy the equation for that system are its own. -/
theorem holds_constantsUnique {w : World} {s : System} {k α : ℝ}
    (h : holds w s) (h' : holdsWith w.eta s k α) : w.K s = k ∧ w.a s = α :=
  Proofs.holdsWith_unique w.eta s (w.K s) (w.a s) k α h h' (K_pos_of_holds h)

theorem constantsUnique : Statements.constantsUnique :=
  fun _ _ _ _ h h' => holds_constantsUnique h h'

/-- Non-emptiness for S2: a measurement for which a pair of constants exists,
namely $(K,a) = (3,2)$. -/
theorem constantsUnique_nonempty :
    ∃ (eta : System → Sample → ℝ) (s : System), holdsWith eta s 3 2 :=
  ⟨W.eta, ⟨0, 0, 0⟩, fun _ => rfl⟩

/-- In that world the pair is genuinely pinned down: $(3,3)$ does not work. -/
theorem W_not_holdsWith_33 (s : System) : ¬ holdsWith W.eta s 3 3 := by
  intro h
  have h2 := h (Proofs.sample 2 (by norm_num))
  rw [W_eta, Proofs.sample_Mv] at h2
  norm_num at h2

/-- In that world the pair is genuinely pinned down: $(4,2)$ does not work. -/
theorem W_not_holdsWith_42 (s : System) : ¬ holdsWith W.eta s 4 2 := by
  intro h
  have h1 := h (Proofs.sample 1 Real.zero_lt_one)
  rw [W_eta, Proofs.sample_Mv] at h1
  norm_num at h1

/-- Essentiality for S2: the positivity of the data is what makes the exponent
unique. For the zero measurement, $k = 0$ works with every exponent. -/
theorem constantsUnique_essential :
    ¬ ∀ (eta : System → Sample → ℝ) (s : System) (k α k' α' : ℝ),
        holdsWith eta s k α → holdsWith eta s k' α' → k = k' ∧ α = α' := by
  intro h
  have h0 := h (fun _ _ => (0 : ℝ)) ⟨0, 0, 0⟩ 0 0 0 1
    (Proofs.holdsWith_zero _ (fun _ _ => rfl) _ 0)
    (Proofs.holdsWith_zero _ (fun _ _ => rfl) _ 1)
  norm_num at h0

/-! ### S3: two samples determine the constants -/

/-- **S3.** In a system obeying the equation, two samples with different
molecular weights determine $a$ and $K$. -/
theorem holds_twoPoint {w : World} {s : System} {x₁ x₂ : Sample}
    (h : holds w s) (hne : x₁.Mv ≠ x₂.Mv) :
    w.a s = (Real.log (w.eta s x₁) - Real.log (w.eta s x₂)) /
      (Real.log x₁.Mv - Real.log x₂.Mv)
    ∧ w.K s = w.eta s x₁ / x₁.Mv ^ w.a s := by
  have hk : 0 < w.K s := K_pos_of_holds h
  have hl := ((holds_iff_logLinear w s).1 h).2
  have hl1 := hl x₁
  have hl2 := hl x₂
  have hne' : Real.log x₁.Mv ≠ Real.log x₂.Mv := by
    intro e
    apply hne
    rw [← Real.exp_log x₁.Mv_pos, e, Real.exp_log x₂.Mv_pos]
  refine ⟨?_, ?_⟩
  · apply (eq_div_iff (sub_ne_zero.mpr hne')).2
    have hd : w.a s * (Real.log x₁.Mv - Real.log x₂.Mv)
        = w.a s * Real.log x₁.Mv - w.a s * Real.log x₂.Mv := by ring
    linarith
  · apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos x₁.Mv_pos _))).2
    exact (h x₁).symm

theorem twoPoint : Statements.twoPoint := fun _ _ _ _ h hne => holds_twoPoint h hne

/-- Non-emptiness for S3: a system obeying the equation, and two samples of
molecular weights $4$ and $9$. -/
theorem twoPoint_nonempty :
    ∃ (w : World) (s : System) (x₁ x₂ : Sample), holds w s ∧ x₁.Mv ≠ x₂.Mv := by
  refine ⟨W, ⟨0, 0, 0⟩, Proofs.sample 4 (by norm_num), Proofs.sample 9 (by norm_num),
    W_holds _, ?_⟩
  simp only [Proofs.sample_Mv]
  norm_num

/-- A concrete instance of S3 with $K = 3$, $a = 2$ and samples $M_v = 4$, $M_v = 9$:
$$\frac{\ln 48 - \ln 243}{\ln 4 - \ln 9} = 2, \qquad \frac{48}{4^2} = 3.$$ -/
theorem twoPoint_instance :
    (Real.log 48 - Real.log 243) / (Real.log 4 - Real.log 9) = 2
    ∧ 48 / (4 : ℝ) ^ 2 = 3 := by
  refine ⟨?_, by norm_num⟩
  have h49 : Real.log (4 : ℝ) - Real.log 9 ≠ 0 := by
    intro e0
    have e : Real.log (4 : ℝ) = Real.log 9 := sub_eq_zero.mp e0
    have he : (4 : ℝ) = 9 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), e, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
    norm_num at he
  rw [show (48 : ℝ) = 3 * 4 ^ 2 by norm_num, show (243 : ℝ) = 3 * 9 ^ 2 by norm_num,
    Real.log_mul (by norm_num) (pow_ne_zero 2 (by norm_num)),
    Real.log_mul (by norm_num) (pow_ne_zero 2 (by norm_num)), Real.log_pow, Real.log_pow]
  field_simp
  ring

/-- Essentiality for S3: the hypothesis $M_{v,1} \neq M_{v,2}$ cannot be
dropped. For a sample compared with itself the ratio is $0$, not $a = 2$. -/
theorem twoPoint_essential :
    ¬ ((Real.log 48 - Real.log 48) / (Real.log 4 - Real.log 4) = 2) := by simp

/-! ### S4: recovering the molecular weight -/

/-- **S4.** In a system obeying the equation with $a \neq 0$, the
viscosity-average molecular weight is recovered from the intrinsic viscosity:
$M_v = ([\eta]/K)^{1/a}$. -/
theorem holds_inverse {w : World} {s : System} (h : holds w s) (hα : w.a s ≠ 0)
    (x : Sample) : x.Mv = (w.eta s x / w.K s) ^ (1 / w.a s) := by
  have hk : 0 < w.K s := K_pos_of_holds h
  have e : w.eta s x / w.K s = x.Mv ^ w.a s := by
    apply (div_eq_iff (ne_of_gt hk)).2
    rw [h x]
    exact mul_comm _ _
  rw [e, Proofs.rpow_mul_inv x.Mv_pos hα]

/-- Consequently $[\eta]$ separates samples of different molecular weight. -/
theorem holds_injective {w : World} {s : System} (h : holds w s) (hα : w.a s ≠ 0)
    {x y : Sample} (hη : w.eta s x = w.eta s y) : x.Mv = y.Mv := by
  rw [holds_inverse h hα x, holds_inverse h hα y, hη]

theorem inverse : Statements.inverse := fun _ _ h hα _ => holds_inverse h hα _

/-- Non-emptiness for S4: a system obeying the equation with $a = 2 \neq 0$. -/
theorem inverse_nonempty : ∃ (w : World) (s : System), holds w s ∧ w.a s ≠ 0 :=
  ⟨W, ⟨0, 0, 0⟩, W_holds _, by rw [W_a]; norm_num⟩

/-- A concrete instance of S4 with $K = 3$, $a = 2$ at $M_v = 9$:
$9 = (243/3)^{1/2} = 81^{1/2}$. -/
theorem inverse_instance : ((243 : ℝ) / 3) ^ (1 / (2 : ℝ)) = 9 := by
  rw [show (243 : ℝ) / 3 = (9 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    one_div, mul_inv_cancel₀ (by norm_num), Real.rpow_one]

/-- Essentiality for S4: the hypothesis $a \neq 0$ cannot be dropped. For $a = 0$
one has $(K/K)^{1/0} = 1 \neq M_v$ at $M_v = 4$. -/
theorem inverse_essential : ((2 : ℝ) / 2) ^ (1 / (0 : ℝ)) ≠ (4 : ℝ) := by simp

/-! ### S5: the direction of the dependence -/

/-- **S5 (increasing case).** In a system obeying the equation, $[\eta]$ is
strictly increasing in $M_v$ if and only if $a > 0$. -/
theorem holds_increasing_iff {w : World} {s : System} (h : holds w s) :
    (∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → w.eta s x₁ < w.eta s x₂) ↔ 0 < w.a s := by
  have hk : 0 < w.K s := K_pos_of_holds h
  constructor
  · intro hmono
    have h12 := hmono (Proofs.sample 1 Real.zero_lt_one) (Proofs.sample 2 (by norm_num))
      (by simp only [Proofs.sample_Mv]; norm_num)
    rw [h _, h _] at h12
    simp only [Proofs.sample_Mv, Real.one_rpow] at h12
    exact (Proofs.one_lt_rpow_iff (by norm_num) _).1 (lt_of_mul_lt_mul_left h12 hk.le)
  · intro hα x₁ x₂ hlt
    rw [h x₁, h x₂]
    exact mul_lt_mul_of_pos_left (Proofs.rpow_lt_rpow_of_pos x₁.Mv_pos x₂.Mv_pos hlt hα) hk

/-- **S5 (decreasing case).** In a system obeying the equation, $[\eta]$ is
strictly decreasing in $M_v$ if and only if $a < 0$. -/
theorem holds_decreasing_iff {w : World} {s : System} (h : holds w s) :
    (∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → w.eta s x₂ < w.eta s x₁) ↔ w.a s < 0 := by
  have hk : 0 < w.K s := K_pos_of_holds h
  constructor
  · intro hmono
    have h12 := hmono (Proofs.sample 1 Real.zero_lt_one) (Proofs.sample 2 (by norm_num))
      (by simp only [Proofs.sample_Mv]; norm_num)
    rw [h _, h _] at h12
    simp only [Proofs.sample_Mv, Real.one_rpow] at h12
    exact (Proofs.rpow_lt_one_iff (by norm_num) _).1 (lt_of_mul_lt_mul_left h12 hk.le)
  · intro hα x₁ x₂ hlt
    rw [h x₁, h x₂]
    exact mul_lt_mul_of_pos_left (Proofs.rpow_lt_rpow_of_neg x₁.Mv_pos x₂.Mv_pos hlt hα) hk

/-- **S5 (constant case).** In a system obeying the equation, $[\eta]$ is
constant, equal to $K$, if and only if $a = 0$. -/
theorem holds_const_iff {w : World} {s : System} (h : holds w s) :
    (∀ x : Sample, w.eta s x = w.K s) ↔ w.a s = 0 := by
  have hk : 0 < w.K s := K_pos_of_holds h
  constructor
  · intro hconst
    have h2 := hconst (Proofs.sample 2 (by norm_num))
    rw [h (Proofs.sample 2 (by norm_num))] at h2
    simp only [Proofs.sample_Mv] at h2
    have h3 : (2 : ℝ) ^ w.a s = 1 := by
      apply mul_left_cancel₀ (ne_of_gt hk)
      rw [mul_one]
      exact h2
    exact (Proofs.rpow_eq_one_iff (by norm_num) _).1 h3
  · intro h0 x
    rw [h x, h0, Real.rpow_zero, mul_one]

theorem holds_monotonicity {w : World} {s : System} (h : holds w s) :
    ((∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → w.eta s x₁ < w.eta s x₂) ↔ 0 < w.a s)
    ∧ ((∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → w.eta s x₂ < w.eta s x₁) ↔ w.a s < 0)
    ∧ ((∀ x : Sample, w.eta s x = w.K s) ↔ w.a s = 0) :=
  ⟨holds_increasing_iff h, holds_decreasing_iff h, holds_const_iff h⟩

theorem monotonicity : Statements.monotonicity := fun _ _ h => holds_monotonicity h

/-- Non-emptiness for S5: a system obeying the equation (here $a = 2$). -/
theorem monotonicity_nonempty : ∃ (w : World) (s : System), holds w s :=
  ⟨W, ⟨0, 0, 0⟩, W_holds _⟩

/-- In the world with $a = 2$, the intrinsic viscosity is strictly increasing
in $M_v$. -/
theorem W_increasing :
    ∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → W.eta ⟨0, 0, 0⟩ x₁ < W.eta ⟨0, 0, 0⟩ x₂ := by
  intro x₁ x₂ hlt
  rw [W_eta, W_eta, Real.rpow_two, Real.rpow_two]
  have hsq : x₁.Mv ^ 2 < x₂.Mv ^ 2 := by
    have hp1 : 0 < (x₂.Mv - x₁.Mv) * x₁.Mv := mul_pos (sub_pos_of_lt hlt) x₁.Mv_pos
    have hp2 : 0 < (x₂.Mv - x₁.Mv) * x₂.Mv := mul_pos (sub_pos_of_lt hlt) x₂.Mv_pos
    nlinarith
  exact mul_lt_mul_of_pos_left hsq (by norm_num)

/-- A world with $K = 2$ and $a = 0$ in every system: $[\eta] = K$ constantly. -/
noncomputable def Wzero : World := Proofs.ideal (fun _ => 2) (fun _ => 0) (fun _ => by norm_num)

theorem Wzero_eta_rpow (s : System) (x : Sample) : Wzero.eta s x = 2 * x.Mv ^ (0 : ℝ) := rfl

theorem Wzero_eta (s : System) (x : Sample) : Wzero.eta s x = 2 := by
  rw [Wzero_eta_rpow, Real.rpow_zero, mul_one]

theorem Wzero_const (s : System) : ∀ x : Sample, Wzero.eta s x = Wzero.K s := by
  intro x
  rw [Wzero_eta]
  rfl

/-- In the world with $a = 0$ the intrinsic viscosity is constant, hence not
increasing. -/
theorem Wzero_not_increasing :
    ¬ ∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → Wzero.eta ⟨0, 0, 0⟩ x₁ < Wzero.eta ⟨0, 0, 0⟩ x₂ := by
  intro h
  have h12 := h (Proofs.sample 1 Real.zero_lt_one) (Proofs.sample 2 (by norm_num))
    (by simp only [Proofs.sample_Mv]; norm_num)
  rw [Wzero_eta, Wzero_eta] at h12
  exact lt_irrefl _ h12

/-- In the world with $a = 2$ the intrinsic viscosity is not decreasing. -/
theorem W_not_decreasing :
    ¬ ∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → W.eta ⟨0, 0, 0⟩ x₂ < W.eta ⟨0, 0, 0⟩ x₁ := by
  intro h
  have h12 := h (Proofs.sample 1 Real.zero_lt_one) (Proofs.sample 2 (by norm_num))
    (by simp only [Proofs.sample_Mv]; norm_num)
  rw [W_eta, W_eta, Real.rpow_two, Real.rpow_two] at h12
  simp only [Proofs.sample_Mv] at h12
  norm_num at h12

/-- In the world with $a = 2$ the intrinsic viscosity is not constant. -/
theorem W_not_const : ¬ ∀ x : Sample, W.eta ⟨0, 0, 0⟩ x = W.K ⟨0, 0, 0⟩ := by
  intro h
  have h4 := h (Proofs.sample 4 (by norm_num))
  rw [W_eta, W_K, Proofs.sample_Mv, Real.rpow_two] at h4
  norm_num at h4

/-- A world with $K = 3$ and $a = -2$ in every system. -/
noncomputable def Wneg : World := Proofs.ideal (fun _ => 3) (fun _ => -2) (fun _ => by norm_num)

theorem Wneg_eta (s : System) (x : Sample) : Wneg.eta s x = 3 * x.Mv ^ (-(2 : ℝ)) := rfl

theorem Wneg_K (s : System) : Wneg.K s = 3 := rfl

/-- In the world with $a = -2$, the intrinsic viscosity is strictly decreasing
in $M_v$. -/
theorem Wneg_decreasing :
    ∀ x₁ x₂ : Sample, x₁.Mv < x₂.Mv → Wneg.eta ⟨0, 0, 0⟩ x₂ < Wneg.eta ⟨0, 0, 0⟩ x₁ := by
  intro x₁ x₂ hlt
  rw [Wneg_eta, Wneg_eta]
  have e : ∀ m : ℝ, 0 < m → m ^ (-(2 : ℝ)) = 1 / m ^ 2 := by
    intro m hm
    rw [Real.rpow_neg hm.le, Real.rpow_two, inv_eq_one_div]
  rw [e _ x₂.Mv_pos, e _ x₁.Mv_pos]
  have hsq : x₁.Mv ^ 2 < x₂.Mv ^ 2 := by
    have hp1 : 0 < (x₂.Mv - x₁.Mv) * x₁.Mv := mul_pos (sub_pos_of_lt hlt) x₁.Mv_pos
    have hp2 : 0 < (x₂.Mv - x₁.Mv) * x₂.Mv := mul_pos (sub_pos_of_lt hlt) x₂.Mv_pos
    nlinarith
  exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (sq_pos_of_pos x₁.Mv_pos) hsq)
    (by norm_num)

/-! ### S6 and S7: non-emptiness and non-triviality of the equation itself -/

theorem consistent : Statements.consistent := by
  refine ⟨Proofs.ideal (fun s => (s.solvent : ℝ) + 1) (fun s => s.T / 600)
      (fun s => by
        dsimp only
        have hn : (0 : ℝ) ≤ (s.solvent : ℝ) := Nat.cast_nonneg _
        linarith),
    fun _ => fun _ => rfl, ?_, ?_⟩
  · rw [Proofs.ideal_K, Proofs.ideal_K]
    norm_num
  · rw [Proofs.ideal_a, Proofs.ideal_a]
    norm_num

theorem empirical : Statements.empirical :=
  ⟨Proofs.shifted, fun s k α => Proofs.not_holdsWith_shifted s k α⟩

/-! ### S8 and S9: the equation for every system -/

/-- **S8.** For every system at once: the equation holds iff $K > 0$ and the
log–log form holds, system by system. -/
theorem holdsAll_iff (w : World) :
    holdsAll w ↔ ∀ s : System, 0 < w.K s ∧ logLinear w s :=
  forall_congr' fun s => holds_iff_logLinear w s

theorem allSystems : Statements.allSystems := fun w => holdsAll_iff w

theorem W_holdsAll : holdsAll W := fun s => W_holds s

/-- Non-emptiness for S8: a world obeying the equation in every system. -/
theorem allSystems_nonempty : ∃ w : World, holdsAll w := ⟨W, W_holdsAll⟩

/-- **S9.** If the equation holds in every system, the constants are unique as
functions of the system: the dependence of $K$ and $a$ on the system is well
defined. -/
theorem holdsAll_constantsUnique {w : World} (h : holdsAll w) {f g : System → ℝ}
    (hf : ∀ s, holdsWith w.eta s (f s) (g s)) : f = w.K ∧ g = w.a :=
  ⟨funext fun s => (holds_constantsUnique (h s) (hf s)).1.symm,
   funext fun s => (holds_constantsUnique (h s) (hf s)).2.symm⟩

theorem constantsAsFunctions : Statements.constantsAsFunctions :=
  fun _ h _ _ hf => holdsAll_constantsUnique h hf

/-- Non-emptiness for S9, evaluated: in the world $W$ the constants, as
functions of the system, are the constant functions $3$ and $2$. -/
theorem W_constantsAsFunctions :
    (fun _ => (3 : ℝ)) = W.K ∧ (fun _ => (2 : ℝ)) = W.a :=
  holdsAll_constantsUnique W_holdsAll (fun _ _ => by rfl)

end MarkHouwink
