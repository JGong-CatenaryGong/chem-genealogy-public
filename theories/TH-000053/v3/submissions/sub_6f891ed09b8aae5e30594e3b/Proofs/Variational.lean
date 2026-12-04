import Proofs.Properties

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Variational module / 变分模块.

  【中文】本模块证明理论卡关于 HF 能量与相关能的两条陈述：
  * 「HF 能量是精确非相对论能量的上界」——`hf_energy_ge_exact`、`hf_upper_bound_chain`、
    `hf_optimal_tightest`；证明使用结构字段 `exact_le`（变分原理）、`det_admissible`（单一 Slater
    行列式是容许试探态）与 `hf_optimal`（HF 对行列式作变分优化）；
  * 「其差额定义相关能」——`correlationEnergy_nonpos`、`energy_add_correlationEnergy`、
    `correlationEnergy_eq_zero_iff`，以及等号情形 `hf_exact_of_determinant_ground`。
  另给出与 kernel `VariationalInterface` 对齐的实例化 `toVariationalInterface`。

  [English] This module proves the two card statements about the HF energy and the correlation energy:
  * "The HF energy is an upper bound to the exact nonrelativistic energy" — `hf_energy_ge_exact`,
    `hf_upper_bound_chain`, `hf_optimal_tightest`; the proofs use the structure fields `exact_le`
    (variational principle), `det_admissible` (a single Slater determinant is an admissible trial state) and
    `hf_optimal` (HF optimizes over determinants);
  * "the difference defines the correlation energy" — `correlationEnergy_nonpos`,
    `energy_add_correlationEnergy`, `correlationEnergy_eq_zero_iff`, and the equality case
    `hf_exact_of_determinant_ground`.
  It also provides the instantiation `toVariationalInterface` aligned with the kernel
  `VariationalInterface`.
-/

namespace HFSCF

open ChemLean.Kernel

namespace HFRayleigh

variable {State : Type*}

/-! ### HF 能量是精确能量的上界 / The HF energy upper-bounds the exact energy -/

/-- 【中文】HF 能量是精确非相对论能量的上界：$E_{\mathrm{exact}}\le E_{\mathrm{HF}}$。证明：HF 行列式是
单一 Slater 行列式，因而是容许试探态，再由变分原理即得。

[English] The HF energy is an upper bound to the exact nonrelativistic energy:
$E_{\mathrm{exact}}\le E_{\mathrm{HF}}$. Proof: the HF determinant is a single Slater determinant, hence an
admissible trial state, and the variational principle applies. -/
theorem hf_energy_ge_exact (V : HFRayleigh State) : V.Eexact ≤ V.EHF :=
  V.exact_le V.hf (V.det_admissible V.hf V.hf_isDet)

/-- 【中文】HF 对行列式作变分优化：任一单一 Slater 行列式的能量都不低于 HF 能量。

[English] HF optimizes over determinants: no single Slater determinant has energy below the HF energy. -/
theorem hf_energy_le_det (V : HFRayleigh State) {s : State} (hs : V.IsDeterminant s) :
    V.EHF ≤ V.energy s :=
  V.hf_optimal s hs

/-- 【中文】上界链：$E_{\mathrm{exact}}\le E_{\mathrm{HF}}\le E(\text{任一 Slater 行列式})$。

[English] The bound chain: $E_{\mathrm{exact}}\le E_{\mathrm{HF}}\le E(\text{any Slater determinant})$. -/
theorem hf_upper_bound_chain (V : HFRayleigh State) {s : State} (hs : V.IsDeterminant s) :
    V.Eexact ≤ V.EHF ∧ V.EHF ≤ V.energy s :=
  ⟨V.hf_energy_ge_exact, V.hf_energy_le_det hs⟩

/-- 【中文】HF 给出行列式类中最好的上界：对任一单一 Slater 行列式，HF 能量是精确能量与该行列式能量之间
最紧的上界。

[English] HF gives the best upper bound inside the determinant class: for any single Slater determinant, the HF
energy is the tightest upper bound between the exact energy and that determinant's energy. -/
theorem hf_optimal_tightest (V : HFRayleigh State) {s : State} (hs : V.IsDeterminant s) :
    V.Eexact ≤ V.EHF ∧ V.EHF ≤ V.energy s ∧ V.Eexact ≤ V.energy s :=
  ⟨V.hf_energy_ge_exact, V.hf_energy_le_det hs,
    le_trans V.hf_energy_ge_exact (V.hf_energy_le_det hs)⟩

/-! ### 相关能 / The correlation energy -/

/-- 【中文】相关能非正：$E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}\le 0$，即相关能是
HF 能量相对精确能量的缺失部分。

[English] The correlation energy is nonpositive: $E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}\le0$,
i.e. it is the part missing from the HF energy relative to the exact energy. -/
theorem correlationEnergy_nonpos (V : HFRayleigh State) : V.correlationEnergy ≤ 0 := by
  unfold correlationEnergy
  have h : V.Eexact ≤ V.EHF := V.hf_energy_ge_exact
  linarith

/-- 【中文】能量分解：$E_{\mathrm{HF}}+E_{\mathrm{corr}}=E_{\mathrm{exact}}$，即相关能正是精确能量与
HF 能量之差。

[English] Energy decomposition: $E_{\mathrm{HF}}+E_{\mathrm{corr}}=E_{\mathrm{exact}}$, i.e. the
correlation energy is exactly the difference between the exact and the HF energy. -/
theorem energy_add_correlationEnergy (V : HFRayleigh State) :
    V.EHF + V.correlationEnergy = V.Eexact := by
  unfold correlationEnergy
  ring

/-- 【中文】相关能为零当且仅当 HF 能量等于精确能量。

[English] The correlation energy vanishes if and only if the HF energy equals the exact energy. -/
theorem correlationEnergy_eq_zero_iff (V : HFRayleigh State) :
    V.correlationEnergy = 0 ↔ V.EHF = V.Eexact := by
  unfold correlationEnergy
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- 【中文】等号情形：若精确基态本身可由单一 Slater 行列式表示，则 HF 能量等于精确能量、相关能为零。

[English] Equality case: if the exact ground state is itself representable by a single Slater determinant,
then the HF energy equals the exact energy and the correlation energy vanishes. -/
theorem hf_exact_of_determinant_ground (V : HFRayleigh State)
    (h : ∃ s : State, V.IsDeterminant s ∧ V.energy s = V.Eexact) :
    V.EHF = V.Eexact ∧ V.correlationEnergy = 0 := by
  obtain ⟨s, hs, hE⟩ := h
  have hle : V.EHF ≤ V.Eexact := by
    have h1 : V.EHF ≤ V.energy s := V.hf_energy_le_det hs
    linarith
  have hge : V.Eexact ≤ V.EHF := V.hf_energy_ge_exact
  have heq : V.EHF = V.Eexact := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  unfold correlationEnergy
  linarith

/-! ### 与 kernel `VariationalInterface` 的对齐 / Alignment with the kernel `VariationalInterface` -/

/-- 【中文】把 `HFRayleigh` 实例化为 kernel 的 `VariationalInterface`。理论卡只给出能量上界而没有给出
谱，因此能级阶梯取常值 $E_{\mathrm{exact}}$（`ground_le` 由自反性给出）；试探态能量泛函与容许性分别
取 `energy` 与 `admissible`。

[English] Instantiate `HFRayleigh` as the kernel `VariationalInterface`. The card states only an energy
bound and no spectrum, so the energy ladder is the constant $E_{\mathrm{exact}}$ (`ground_le` is
reflexivity); the trial-state energy functional and admissibility are `energy` and `admissible`. -/
def toVariationalInterface (V : HFRayleigh State) : VariationalInterface State where
  energy := fun _ : ℕ => V.Eexact
  ground_le := fun _ => le_rfl
  energyExpectation := V.energy
  wellBehaved := V.admissible
  normalized := V.admissible
  convention := V.convention

/-- 【中文】kernel 实例的试探态能量泛函就是 `HFRayleigh.energy`。

[English] The trial-state energy functional of the kernel instance is `HFRayleigh.energy`. -/
theorem toVariationalInterface_energyExpectation (V : HFRayleigh State) (s : State) :
    (V.toVariationalInterface).energyExpectation s = V.energy s := rfl

/-- 【中文】kernel 实例的能级阶梯满足 kernel 的基态下界性质。

[English] The energy ladder of the kernel instance satisfies the kernel ground-level lower bound. -/
theorem toVariationalInterface_ground_le (V : HFRayleigh State) (n : ℕ) :
    (V.toVariationalInterface).energy 0 ≤ (V.toVariationalInterface).energy n :=
  SpectralModel.ground_le_apply (V.toVariationalInterface).toSpectralModel n

/-- 【中文】kernel 实例在 HF 行列式上的能量期望值就是 $E_{\mathrm{HF}}$。

[English] The energy expectation value of the kernel instance on the HF determinant is $E_{\mathrm{HF}}$. -/
theorem toVariationalInterface_hf (V : HFRayleigh State) :
    (V.toVariationalInterface).energyExpectation V.hf = V.EHF := rfl

end HFRayleigh

end HFSCF
