/-
  Theory TH-000187 — Faraday Electrolysis Laws and Charge–Matter Equivalence
  Core derivations.

  This module discharges the card's claims for the model fixed in
  `Definitions.lean` and the propositions fixed in `Statements.lean`:

  * the closed forms `FARADAY.amountOfCharge_eq` and `FARADAY.massOfCharge_eq`
    obtained from the two-step construction (charge conservation, then electron
    stoichiometry);
  * the primary theorem `FARADAY.faraday_laws`: charge conservation and
    stoichiometry give `n_j = Q / (ν F)` and `m_j = M_j Q / (ν F)`;
  * the characterization `FARADAY.amount_eq_iff_conservation`, which shows that
    the closed form is equivalent to the two conservation premises;
  * the constant-current results `FARADAY.chargeOfCurrent_const`,
    `FARADAY.constant_current_amount`, `FARADAY.constant_current_mass` and the
    additivity / positivity results for the charge integral;
  * the second law `FARADAY.second_law_equivalent_weight` and
    `FARADAY.second_law`;
  * the partial-efficiency results and the explicit charge partitioning
    `FARADAY.partition_charge_conservation`;
  * the microscopic route `FARADAY.amount_of_electron_count` through
    `F = N_A e`;
  * the unpacking and instantiation theorems for `FARADAY.FaradaicConversion`.

  理论卡 TH-000187 —— Faraday 电解定律与电荷-物质当量关系，核心推导。

  本模块对 `Definitions.lean` 固定的模型与 `Statements.lean` 固定的命题给出证明：
  由两步构造（电荷守恒、电子化学计量）得到闭式 `FARADAY.amountOfCharge_eq` 与
  `FARADAY.massOfCharge_eq`；主定理 `FARADAY.faraday_laws`（由电荷守恒与化学计量得
  `n_j = Q / (ν F)` 与 `m_j = M_j Q / (ν F)`）；刻画定理
  `FARADAY.amount_eq_iff_conservation`（闭式与两条守恒前提等价）；恒电流结果
  `FARADAY.chargeOfCurrent_const`、`FARADAY.constant_current_amount`、
  `FARADAY.constant_current_mass` 以及电荷积分的可加性与非负性；第二定律
  `FARADAY.second_law_equivalent_weight` 与 `FARADAY.second_law`；部分效率结果与显式
  电荷分配 `FARADAY.partition_charge_conservation`；经 `F = N_A e` 的微观路径
  `FARADAY.amount_of_electron_count`；以及 `FARADAY.FaradaicConversion` 的解包与实例化
  定理。
-/
import Definitions
import Statements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace FARADAY

open ChemLean.Kernel MeasureTheory

/-! ### Closed forms of the channel quantities -/

/-- Charge conservation in closed form: `n_e F = Q`. -/
theorem electronMoles_mul_faraday (c : FaradaicChannel) (Q : ℝ) :
    c.electronMoles Q * c.faraday = Q :=
  div_mul_cancel₀ Q c.faraday_ne_zero

/-- The amount of product is `n_j = Q / (ν F)`: the two-step construction
    `n_e = Q / F`, `n_j = n_e / ν` collapses to the card's closed form. -/
theorem amountOfCharge_eq (c : FaradaicChannel) (Q : ℝ) :
    c.amountOfCharge Q = Q / (c.ν * c.faraday) := by
  unfold FaradaicChannel.amountOfCharge FaradaicChannel.electronMoles
  rw [div_div, mul_comm]

/-- The mass of product is `m_j = M_j Q / (ν F)`. -/
theorem massOfCharge_eq (c : FaradaicChannel) (Q : ℝ) :
    c.massOfCharge Q = c.M * Q / (c.ν * c.faraday) := by
  unfold FaradaicChannel.massOfCharge FaradaicChannel.massOfAmount
  rw [amountOfCharge_eq]
  ring

/-- The amount of product in terms of Avogadro's constant and the elementary
    charge, using the card's `F = N_A e`. -/
theorem amountOfCharge_eq_avogadro (c : FaradaicChannel) (Q : ℝ) :
    c.amountOfCharge Q = Q / (c.ν * (c.constants.NA * c.constants.eCharge)) := by
  rw [amountOfCharge_eq, c.faraday_eq]

/-! ### Positivity, linearity and monotonicity of the conversion -/

theorem amountOfCharge_pos (c : FaradaicChannel) {Q : ℝ} (hQ : 0 < Q) :
    0 < c.amountOfCharge Q := by
  rw [amountOfCharge_eq]
  exact div_pos hQ c.ν_faraday_pos

theorem amountOfCharge_nonneg (c : FaradaicChannel) {Q : ℝ} (hQ : 0 ≤ Q) :
    0 ≤ c.amountOfCharge Q := by
  rw [amountOfCharge_eq]
  exact div_nonneg hQ (le_of_lt c.ν_faraday_pos)

theorem massOfCharge_pos (c : FaradaicChannel) {Q : ℝ} (hQ : 0 < Q) :
    0 < c.massOfCharge Q := by
  rw [massOfCharge_eq]
  exact div_pos (mul_pos c.M_pos hQ) c.ν_faraday_pos

theorem massOfCharge_nonneg (c : FaradaicChannel) {Q : ℝ} (hQ : 0 ≤ Q) :
    0 ≤ c.massOfCharge Q := by
  rw [massOfCharge_eq]
  exact div_nonneg (mul_nonneg (le_of_lt c.M_pos) hQ) (le_of_lt c.ν_faraday_pos)

theorem equivalentWeight_pos (c : FaradaicChannel) : 0 < c.equivalentWeight :=
  div_pos c.M_pos c.ν_pos

/-- First law, additivity: the amount formed is additive in the charge. -/
theorem amountOfCharge_add (c : FaradaicChannel) (Q₁ Q₂ : ℝ) :
    c.amountOfCharge (Q₁ + Q₂) = c.amountOfCharge Q₁ + c.amountOfCharge Q₂ := by
  simp only [amountOfCharge_eq]
  ring

/-- First law, homogeneity: the amount formed is proportional to the charge. -/
theorem amountOfCharge_smul (c : FaradaicChannel) (a Q : ℝ) :
    c.amountOfCharge (a * Q) = a * c.amountOfCharge Q := by
  simp only [amountOfCharge_eq]
  ring

/-- First law, monotonicity: more charge gives at least as much product. -/
theorem amountOfCharge_mono (c : FaradaicChannel) {Q₁ Q₂ : ℝ} (h : Q₁ ≤ Q₂) :
    c.amountOfCharge Q₁ ≤ c.amountOfCharge Q₂ := by
  simp only [amountOfCharge_eq]
  exact div_le_div_of_nonneg_right h (le_of_lt c.ν_faraday_pos)

/-- Stoichiometric comparison: for the same charge and the same constants, a
    half-reaction needing more electrons per formula unit forms less product. -/
theorem amountOfCharge_anti_stoich (ci cj : FaradaicChannel) (hc : ci.constants = cj.constants)
    {Q : ℝ} (hQ : 0 ≤ Q) (hν : ci.ν ≤ cj.ν) :
    cj.amountOfCharge Q ≤ ci.amountOfCharge Q := by
  have hF : ci.faraday = cj.faraday := by
    unfold FaradaicChannel.faraday
    rw [hc]
  rw [amountOfCharge_eq, amountOfCharge_eq, hF]
  have hden : ci.ν * cj.faraday ≤ cj.ν * cj.faraday :=
    mul_le_mul_of_nonneg_right hν (le_of_lt cj.faraday_pos)
  exact div_le_div_of_nonneg_left hQ (mul_pos ci.ν_pos cj.faraday_pos) hden

/-! ### The card's laws -/

/-- Amount form of the first law: `n_j = Q / (ν F)` from charge conservation and
    electron stoichiometry. -/
theorem amount_law (c : FaradaicChannel) (Q n_e n_j : ℝ)
    (hcharge : ChargeConservation c Q n_e)
    (hstoich : ElectronStoichiometry c n_e n_j) :
    n_j = Q / (c.ν * c.faraday) := by
  unfold ChargeConservation at hcharge
  unfold ElectronStoichiometry at hstoich
  have hQ : Q = c.ν * n_j * c.faraday := by rw [hcharge, hstoich]
  rw [eq_div_iff c.ν_faraday_ne_zero, hQ]
  ring

/-- Mass form of the first law: `m_j = M_j Q / (ν F)`. -/
theorem mass_law (c : FaradaicChannel) (Q n_e n_j m_j : ℝ)
    (hcharge : ChargeConservation c Q n_e)
    (hstoich : ElectronStoichiometry c n_e n_j)
    (hmass : MolarMassRelation c n_j m_j) :
    m_j = c.M * Q / (c.ν * c.faraday) := by
  unfold ChargeConservation at hcharge
  unfold ElectronStoichiometry at hstoich
  unfold MolarMassRelation at hmass
  have hQ : Q = c.ν * n_j * c.faraday := by rw [hcharge, hstoich]
  rw [hmass, eq_div_iff c.ν_faraday_ne_zero, hQ]
  ring

/-- The card's central claim: with unit faradaic efficiency, charge conservation
    `Q = n_e F` and electron stoichiometry `n_e = ν n_j` give `n_j = Q / (ν F)`,
    and with `m_j = M_j n_j` also `m_j = M_j Q / (ν F)`. -/
theorem faraday_laws (c : FaradaicChannel) (Q n_e n_j m_j : ℝ)
    (hcharge : ChargeConservation c Q n_e)
    (hstoich : ElectronStoichiometry c n_e n_j)
    (hmass : MolarMassRelation c n_j m_j) :
    n_j = Q / (c.ν * c.faraday) ∧ m_j = c.M * Q / (c.ν * c.faraday) :=
  ⟨amount_law c Q n_e n_j hcharge hstoich,
    mass_law c Q n_e n_j m_j hcharge hstoich hmass⟩

/-- Characterization: the closed form `n_j = Q / (ν F)` holds exactly when there
    is an amount of electrons `n_e` satisfying charge conservation and electron
    stoichiometry. -/
theorem amount_eq_iff_conservation (c : FaradaicChannel) (Q n_j : ℝ) :
    n_j = Q / (c.ν * c.faraday) ↔
      ∃ n_e : ℝ, ChargeConservation c Q n_e ∧ ElectronStoichiometry c n_e n_j := by
  constructor
  · intro h
    refine ⟨c.ν * n_j, ?_, rfl⟩
    unfold ChargeConservation
    rw [eq_div_iff c.ν_faraday_ne_zero] at h
    rw [← h]
    ring
  · rintro ⟨n_e, hcharge, hstoich⟩
    exact amount_law c Q n_e n_j hcharge hstoich

/-- Charge–matter equivalence in amount form: `ν F n_j = Q`. -/
theorem charge_matter_equivalence (c : FaradaicChannel) (Q : ℝ) :
    c.ν * c.faraday * c.amountOfCharge Q = Q := by
  have hν : c.ν ≠ 0 := c.ν_ne_zero
  have hF : c.faraday ≠ 0 := c.faraday_ne_zero
  rw [amountOfCharge_eq]
  field_simp

/-- Charge–matter equivalence in mass form: `m_j ν F = M_j Q`. -/
theorem mass_charge_equivalence (c : FaradaicChannel) (Q : ℝ) :
    c.massOfCharge Q * (c.ν * c.faraday) = c.M * Q := by
  have hν : c.ν ≠ 0 := c.ν_ne_zero
  have hF : c.faraday ≠ 0 := c.faraday_ne_zero
  rw [massOfCharge_eq]
  field_simp

/-! ### The bundled conversion record: unpacking and instantiation -/

/-- Unpacking: the amount of a conversion record is `Q / (ν F)`. -/
theorem FaradaicConversion.amount_eq {c : FaradaicChannel} (conv : FaradaicConversion c) :
    conv.n_j = conv.Q / (c.ν * c.faraday) :=
  amount_law c conv.Q conv.n_e conv.n_j conv.charge_conservation conv.electron_stoichiometry

/-- Unpacking: the mass of a conversion record is `M_j Q / (ν F)`. -/
theorem FaradaicConversion.mass_eq {c : FaradaicChannel} (conv : FaradaicConversion c) :
    conv.m_j = c.M * conv.Q / (c.ν * c.faraday) :=
  mass_law c conv.Q conv.n_e conv.n_j conv.m_j conv.charge_conservation
    conv.electron_stoichiometry conv.molar_mass

/-- Unpacking: the charge–matter equivalence `m_j ν F = M_j Q` of a record. -/
theorem FaradaicConversion.charge_matter_equivalence {c : FaradaicChannel}
    (conv : FaradaicConversion c) :
    conv.m_j * (c.ν * c.faraday) = c.M * conv.Q := by
  rw [conv.mass_eq]
  exact div_mul_cancel₀ (c.M * conv.Q) c.ν_faraday_ne_zero

/-- Instantiation: every positive charge determines a conversion record whose
    premises are the channel's own conservation laws. -/
noncomputable def FaradaicConversion.ofCharge (c : FaradaicChannel) (Q : ℝ) (hQ : 0 < Q) :
    FaradaicConversion c where
  Q := Q
  Q_pos := hQ
  n_e := c.electronMoles Q
  n_j := c.amountOfCharge Q
  m_j := c.massOfCharge Q
  charge_conservation := by
    unfold ChargeConservation
    exact (div_mul_cancel₀ Q c.faraday_ne_zero).symm
  electron_stoichiometry := by
    unfold ElectronStoichiometry FaradaicChannel.amountOfCharge
    have h : c.ν * (c.electronMoles Q / c.ν) = c.electronMoles Q := by
      rw [mul_comm c.ν, div_mul_cancel₀ _ c.ν_ne_zero]
    exact h.symm
  molar_mass := rfl

/-- Instantiation: the record built from a positive charge satisfies the card's
    closed forms. -/
theorem FaradaicConversion.ofCharge_spec (c : FaradaicChannel) (Q : ℝ) (hQ : 0 < Q) :
    (FaradaicConversion.ofCharge c Q hQ).n_j = Q / (c.ν * c.faraday) ∧
      (FaradaicConversion.ofCharge c Q hQ).m_j = c.M * Q / (c.ν * c.faraday) :=
  ⟨(FaradaicConversion.ofCharge c Q hQ).amount_eq, (FaradaicConversion.ofCharge c Q hQ).mass_eq⟩

/-! ### Constant current and the charge integral -/

/-- For a constant current `I`, the transferred charge is `Q = I t`. -/
theorem chargeOfCurrent_const (I t : ℝ) : chargeOfCurrent (fun _ => I) t = I * t := by
  unfold chargeOfCurrent
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- For a constant current `I`, the amount formed is `n_j = I t / (ν F)`. -/
theorem constant_current_amount (c : FaradaicChannel) (I t : ℝ) :
    c.amountOfCurrent (fun _ => I) t = I * t / (c.ν * c.faraday) := by
  unfold FaradaicChannel.amountOfCurrent
  rw [chargeOfCurrent_const, amountOfCharge_eq]

/-- For a constant current `I`, the mass formed is `m_j = M_j I t / (ν F)`. -/
theorem constant_current_mass (c : FaradaicChannel) (I t : ℝ) :
    c.massOfCurrent (fun _ => I) t = c.M * (I * t) / (c.ν * c.faraday) := by
  unfold FaradaicChannel.massOfCurrent
  rw [chargeOfCurrent_const, massOfCharge_eq]

/-- The charge accumulated between two times is the difference of the cumulative
    charges `Q = ∫₀ᵗ I`. -/
theorem chargeOfCurrent_split {I : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h₁ : IntervalIntegrable I volume 0 t₁) (h₂ : IntervalIntegrable I volume t₁ t₂) :
    (∫ τ in t₁..t₂, I τ) = chargeOfCurrent I t₂ - chargeOfCurrent I t₁ := by
  have h := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  unfold chargeOfCurrent
  linarith

/-- For a current growing linearly as `I(τ) = 2τ`, the transferred charge is
    `Q = t²`: the card's charge integral evaluated by the fundamental theorem of
    calculus. -/
theorem chargeOfCurrent_linear (t : ℝ) : chargeOfCurrent (fun τ => 2 * τ) t = t ^ 2 := by
  unfold chargeOfCurrent
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    intro x _
    have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun τ : ℝ => 2 * τ) volume 0 t :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- A non-negative current over `[0, t]` transfers a non-negative charge. -/
theorem chargeOfCurrent_nonneg {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ∀ τ ∈ Set.Icc 0 t, 0 ≤ I τ) : 0 ≤ chargeOfCurrent I t := by
  unfold chargeOfCurrent
  exact intervalIntegral.integral_nonneg ht hI

/-! ### The second law in equivalent-weight form -/

/-- Second law: products formed separately by the same positive charge `Q` at unit
    efficiency satisfy `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)`. -/
theorem second_law_equivalent_weight (ci cj : FaradaicChannel) (hc : ci.constants = cj.constants)
    (Q : ℝ) (hQ : 0 < Q) :
    ci.massOfCharge Q / cj.massOfCharge Q = (ci.M / ci.ν) / (cj.M / cj.ν) := by
  have hF : ci.faraday = cj.faraday := by
    unfold FaradaicChannel.faraday
    rw [hc]
  have hνi : ci.ν ≠ 0 := ci.ν_ne_zero
  have hνj : cj.ν ≠ 0 := cj.ν_ne_zero
  have hMi : ci.M ≠ 0 := ci.M_ne_zero
  have hMj : cj.M ≠ 0 := cj.M_ne_zero
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  have hFi : ci.faraday ≠ 0 := ci.faraday_ne_zero
  have hFj : cj.faraday ≠ 0 := cj.faraday_ne_zero
  rw [massOfCharge_eq, massOfCharge_eq, hF]
  field_simp

/-- Second law for explicitly given masses obeying the card's mass law. -/
theorem second_law (ci cj : FaradaicChannel) (hc : ci.constants = cj.constants) (Q m_i m_j : ℝ)
    (hQ : 0 < Q) (hi : m_i = ci.M * Q / (ci.ν * ci.faraday))
    (hj : m_j = cj.M * Q / (cj.ν * cj.faraday)) :
    m_i / m_j = (ci.M / ci.ν) / (cj.M / cj.ν) := by
  rw [hi, hj, ← massOfCharge_eq, ← massOfCharge_eq]
  exact second_law_equivalent_weight ci cj hc Q hQ

/-! ### Partial faradaic efficiency and explicit charge partitioning -/

/-- With efficiency `η`, the amount formed is `η Q / (ν F)`. -/
theorem amountWithEfficiency_eq (c : FaradaicChannel) (η Q : ℝ) :
    c.amountWithEfficiency η Q = η * Q / (c.ν * c.faraday) := by
  unfold FaradaicChannel.amountWithEfficiency
  rw [amountOfCharge_eq]

/-- With efficiency `η`, the mass formed is `M_j η Q / (ν F)`. -/
theorem massWithEfficiency_eq (c : FaradaicChannel) (η Q : ℝ) :
    c.massWithEfficiency η Q = c.M * (η * Q) / (c.ν * c.faraday) := by
  unfold FaradaicChannel.massWithEfficiency
  rw [massOfCharge_eq]

/-- The card's replacement of `Q` by `η Q` is linear in `η`. -/
theorem amountWithEfficiency_linear (c : FaradaicChannel) (η Q : ℝ) :
    c.amountWithEfficiency η Q = η * c.amountOfCharge Q := by
  rw [amountWithEfficiency_eq, amountOfCharge_eq]
  ring

/-- Unit faradaic efficiency reproduces the unmodified product formula. -/
theorem amountWithEfficiency_unit (c : FaradaicChannel) (Q : ℝ) :
    c.amountWithEfficiency 1 Q = c.amountOfCharge Q := by
  unfold FaradaicChannel.amountWithEfficiency
  rw [one_mul]

/-- The predicate `UnitFaradaicEfficiency` recovers the unmodified formula. -/
theorem amountWithEfficiency_of_unit (c : FaradaicChannel) {η : ℝ}
    (h : UnitFaradaicEfficiency η) (Q : ℝ) :
    c.amountWithEfficiency η Q = c.amountOfCharge Q := by
  unfold UnitFaradaicEfficiency at h
  rw [h, amountWithEfficiency_unit]

/-- Zero efficiency forms no product. -/
theorem amountWithEfficiency_zero (c : FaradaicChannel) (Q : ℝ) :
    c.amountWithEfficiency 0 Q = 0 := by
  rw [amountWithEfficiency_eq]
  ring

theorem isFaradaicEfficiency_unit : IsFaradaicEfficiency 1 := by
  unfold IsFaradaicEfficiency
  norm_num

theorem amountWithEfficiency_nonneg (c : FaradaicChannel) {η Q : ℝ} (hη : 0 ≤ η) (hQ : 0 ≤ Q) :
    0 ≤ c.amountWithEfficiency η Q := by
  rw [amountWithEfficiency_eq]
  exact div_nonneg (mul_nonneg hη hQ) (le_of_lt c.ν_faraday_pos)

/-- A partial efficiency never forms more product than unit efficiency. -/
theorem amountWithEfficiency_le_unit (c : FaradaicChannel) {η Q : ℝ}
    (hη : IsFaradaicEfficiency η) (hQ : 0 ≤ Q) :
    c.amountWithEfficiency η Q ≤ c.amountOfCharge Q := by
  rw [amountWithEfficiency_eq, amountOfCharge_eq]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hQ hη.2) (le_of_lt c.ν_faraday_pos)

/-- A partial efficiency never forms more mass than unit efficiency. -/
theorem massWithEfficiency_le_unit (c : FaradaicChannel) {η Q : ℝ}
    (hη : IsFaradaicEfficiency η) (hQ : 0 ≤ Q) :
    c.massWithEfficiency η Q ≤ c.massOfCharge Q := by
  rw [massWithEfficiency_eq, massOfCharge_eq]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt c.ν_faraday_pos)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hQ hη.2) (le_of_lt c.M_pos)

/-- The charge consumed by a channel with efficiency `η` is exactly `η Q`. -/
theorem efficiency_charge_eq (c : FaradaicChannel) (η Q : ℝ) :
    c.ν * c.faraday * c.amountWithEfficiency η Q = η * Q := by
  have hν : c.ν ≠ 0 := c.ν_ne_zero
  have hF : c.faraday ≠ 0 := c.faraday_ne_zero
  rw [FaradaicChannel.amountWithEfficiency, FaradaicChannel.amountOfCharge,
    FaradaicChannel.electronMoles, div_div]
  field_simp

/-- Explicit charge partitioning: if the measured charge is split among channels
    with efficiencies summing to `1`, the channel charges add up to `Q` and every
    channel amount is non-negative. -/
theorem partition_charge_conservation {ι : Type*} (s : Finset ι) (c : ι → FaradaicChannel)
    (η : ι → ℝ) (Q : ℝ) (hQ : 0 ≤ Q) (hη : ∀ i ∈ s, IsFaradaicEfficiency (η i))
    (hsum : ∑ i ∈ s, η i = 1) :
    (∑ i ∈ s, (c i).ν * (c i).faraday * (c i).amountWithEfficiency (η i) Q = Q) ∧
      (∀ i ∈ s, 0 ≤ (c i).amountWithEfficiency (η i) Q) := by
  refine ⟨?_, ?_⟩
  · calc ∑ i ∈ s, (c i).ν * (c i).faraday * (c i).amountWithEfficiency (η i) Q
        = ∑ i ∈ s, η i * Q := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact efficiency_charge_eq (c i) (η i) Q
      _ = (∑ i ∈ s, η i) * Q := (Finset.sum_mul s η Q).symm
      _ = Q := by rw [hsum, one_mul]
  · intro i hi
    exact amountWithEfficiency_nonneg (c i) (hη i hi).1 hQ

/-- Two-channel form of the charge partition. -/
theorem partition_two_channels (c₁ c₂ : FaradaicChannel) (η₁ η₂ Q : ℝ) (hsum : η₁ + η₂ = 1) :
    c₁.ν * c₁.faraday * c₁.amountWithEfficiency η₁ Q +
      c₂.ν * c₂.faraday * c₂.amountWithEfficiency η₂ Q = Q := by
  rw [efficiency_charge_eq, efficiency_charge_eq, ← add_mul, hsum, one_mul]

/-! ### The microscopic route through `F = N_A e` -/

/-- Charge quantization, electron counting and Avogadro's constant give the same
    amount `n_j = Q / (ν F)`. -/
theorem amount_of_electron_count (c : FaradaicChannel) (Q N_e N_j n_j : ℝ)
    (hcharge : Q = N_e * c.constants.eCharge)
    (hcount : N_e = c.ν * N_j)
    (havogadro : n_j = N_j / c.constants.NA) :
    n_j = Q / (c.ν * c.faraday) := by
  have hNA : c.constants.NA ≠ 0 := ne_of_gt c.constants.NA_pos
  have he : c.constants.eCharge ≠ 0 := ne_of_gt c.constants.eCharge_pos
  have hν : c.ν ≠ 0 := c.ν_ne_zero
  rw [havogadro, hcharge, hcount, c.faraday_eq]
  field_simp

/-! ### The card's propositions, discharged -/

theorem amountMassLaw_holds (c : FaradaicChannel) : AmountMassLaw c :=
  fun Q n_e n_j m_j hcharge hstoich hmass => faraday_laws c Q n_e n_j m_j hcharge hstoich hmass

theorem constantCurrentLaw_holds (c : FaradaicChannel) : ConstantCurrentLaw c :=
  fun I t => constant_current_amount c I t

theorem equivalentWeightLaw_holds (ci cj : FaradaicChannel) : EquivalentWeightLaw ci cj :=
  fun hc Q hQ => second_law_equivalent_weight ci cj hc Q hQ

theorem efficiencyLaw_holds (c : FaradaicChannel) : EfficiencyLaw c :=
  fun η Q _ => ⟨amountWithEfficiency_eq c η Q, amountWithEfficiency_linear c η Q⟩

theorem chargePartitionLaw_holds {ι : Type*} (s : Finset ι) (c : ι → FaradaicChannel) :
    ChargePartitionLaw s c :=
  fun η Q hQ hη hsum => partition_charge_conservation s c η Q hQ hη hsum

theorem electronCountLaw_holds (c : FaradaicChannel) : ElectronCountLaw c :=
  fun Q N_e N_j n_j hcharge hcount havogadro =>
    amount_of_electron_count c Q N_e N_j n_j hcharge hcount havogadro

end FARADAY
