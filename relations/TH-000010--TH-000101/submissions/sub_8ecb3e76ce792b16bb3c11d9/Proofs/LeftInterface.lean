/-
  Proofs/RACI.lean — verbatim interface copy of the LEFT theory TH-000010 v3
  "Restricted Access to Conical Intersection Mechanism" (RACI), submission
  `sub_07e79259aed16114d790d8bd`, commit 8a87771f895f4c9be13f44555a4614ed282d15cb.

  Namespace `LeftInterface` = verbatim `RACI`. Copied without renaming declarations (only the namespace name
  changes), same signatures and proof bodies, from the accepted artifact's
  `Definitions.lean`, `Proofs/Derivation.lean`, `Proofs/Properties.lean`, `Proofs/Checks.lean` and `Statements.lean`:
  `nonradiativeRate`, `quantumYield`, `SharedParams`, `nonradiativeRate_lt_of_barrier_lt`,
  `nonradiativeRate_lt_iff`, `quantumYield_lt_of_knr_lt`, `quantumYield_lt_iff`,
  `hypothesis_Anr_pos_essential`, `hypothesis_kr_pos_essential`, `hypothesis_T_pos_essential`,
  `raci_mechanism`, `yield_gt_iff_barrier_gt`, `raci_mechanism_of_constants`, `raci_mechanism_of_shared`,
  `raci_mechanism_ofRaw`, `unitShared`, `raci_mechanism_unit_witness`,
  `nonradiativeRate_eq_prefactor_mul_boltzmannWeight`.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace RACI

open ChemLean.Kernel

/-- Nonradiative rate `k_nr = A_nr * exp (-(B / (kB * T)))`. -/
noncomputable def nonradiativeRate (Anr B kB T : ℝ) : ℝ :=
  Anr * Real.exp (-(B / (kB * T)))

/-- Quantum yield `Φ = kr / (kr + knr)`. -/
noncomputable def quantumYield (kr knr : ℝ) : ℝ :=
  kr / (kr + knr)

/-- Shared parameter group of the solution state and the aggregate state. -/
structure SharedParams where
  constants : PhysicalConstants
  kr : ℝ
  kr_pos : 0 < kr
  Anr : ℝ
  Anr_pos : 0 < Anr
  T : ℝ
  T_pos : 0 < T
  convention : QuantityConvention := {
    symbol := "k_r, A_nr, T, k_B"
    unit := "s^-1, s^-1, K, J/K"
    reference := "parameters shared by the solution and aggregate states (RACI mechanism)"
  }

namespace SharedParams

/-- Boltzmann constant `kB` of the parameter group. -/
def kB (M : SharedParams) : ℝ := M.constants.kB

/-- `kB > 0`, supplied by the kernel field `PhysicalConstants.kB_pos`. -/
theorem kB_pos (M : SharedParams) : 0 < M.kB := M.constants.kB_pos

/-- Nonradiative rate of the parameter group at access barrier `B`. -/
noncomputable def rate (M : SharedParams) (B : ℝ) : ℝ :=
  nonradiativeRate M.Anr B M.kB M.T

/-- Quantum yield of the parameter group at access barrier `B`. -/
noncomputable def yieldAt (M : SharedParams) (B : ℝ) : ℝ :=
  quantumYield M.kr (M.rate B)

/-- Instantiation function from explicit hypotheses. -/
def ofRaw (C : PhysicalConstants) (kr Anr T : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) :
    SharedParams :=
  { constants := C, kr := kr, kr_pos := hkr, Anr := Anr, Anr_pos := hAnr, T := T, T_pos := hT }

/-- Unpacking theorem: `ofRaw` agrees field by field with its inputs. -/
theorem ofRaw_fields (C : PhysicalConstants) (kr Anr T : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr)
    (hT : 0 < T) :
    (ofRaw C kr Anr T hkr hAnr hT).constants = C ∧
    (ofRaw C kr Anr T hkr hAnr hT).kr = kr ∧
    (ofRaw C kr Anr T hkr hAnr hT).Anr = Anr ∧
    (ofRaw C kr Anr T hkr hAnr hT).T = T :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The rate of a parameter group built by `ofRaw` is the card formula. -/
theorem rate_ofRaw (C : PhysicalConstants) (kr Anr T B : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr)
    (hT : 0 < T) :
    (ofRaw C kr Anr T hkr hAnr hT).rate B = nonradiativeRate Anr B C.kB T := rfl

/-- The yield of a parameter group built by `ofRaw` is the card formula. -/
theorem yieldAt_ofRaw (C : PhysicalConstants) (kr Anr T B : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr)
    (hT : 0 < T) :
    (ofRaw C kr Anr T hkr hAnr hT).yieldAt B =
      quantumYield kr (nonradiativeRate Anr B C.kB T) := rfl

end SharedParams

/-- Single-level kernel ensemble used only for a mathematical identity with the Boltzmann weight. -/
noncomputable def accessEnsemble (C : PhysicalConstants) (T B : ℝ) (hT : 0 < T) :
    DiscreteEnsemble Unit where
  energy := fun _ => B
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => by norm_num
  beta := 1 / (C.kB * T)
  beta_pos := div_pos one_pos (mul_pos C.kB_pos hT)
  nonempty := ⟨()⟩

/-- The nonradiative rate is positive when `A_nr > 0`. -/
theorem nonradiativeRate_pos {Anr B kB T : ℝ} (hAnr : 0 < Anr) :
    0 < nonradiativeRate Anr B kB T := by
  unfold nonradiativeRate
  exact mul_pos hAnr (Real.exp_pos _)

/-- Equal barriers give equal rates. -/
theorem nonradiativeRate_eq_of_barrier_eq {Anr B₁ B₂ kB T : ℝ} (h : B₁ = B₂) :
    nonradiativeRate Anr B₁ kB T = nonradiativeRate Anr B₂ kB T := by
  rw [h]

/-- A strictly larger barrier gives a strictly smaller nonradiative rate. -/
theorem nonradiativeRate_lt_of_barrier_lt {Anr B₁ B₂ kB T : ℝ}
    (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) (hB : B₁ < B₂) :
    nonradiativeRate Anr B₂ kB T < nonradiativeRate Anr B₁ kB T := by
  unfold nonradiativeRate
  have hkT : 0 < kB * T := mul_pos hkB hT
  have hdiv : B₁ / (kB * T) < B₂ / (kB * T) := div_lt_div_of_pos_right hB hkT
  have hneg : -(B₂ / (kB * T)) < -(B₁ / (kB * T)) := neg_lt_neg hdiv
  have hexp : Real.exp (-(B₂ / (kB * T))) < Real.exp (-(B₁ / (kB * T))) :=
    Real.exp_lt_exp.mpr hneg
  exact mul_lt_mul_of_pos_left hexp hAnr

/-- Bidirectional criterion between the rate comparison and the barrier comparison. -/
theorem nonradiativeRate_lt_iff {Anr B₁ B₂ kB T : ℝ}
    (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) :
    nonradiativeRate Anr B₂ kB T < nonradiativeRate Anr B₁ kB T ↔ B₁ < B₂ := by
  constructor
  · intro h
    unfold nonradiativeRate at h
    have hexp : Real.exp (-(B₂ / (kB * T))) < Real.exp (-(B₁ / (kB * T))) :=
      (mul_lt_mul_iff_of_pos_left hAnr).mp h
    have hneg : -(B₂ / (kB * T)) < -(B₁ / (kB * T)) := Real.exp_lt_exp.mp hexp
    have hdiv : B₁ / (kB * T) < B₂ / (kB * T) := neg_lt_neg_iff.mp hneg
    have hkT : 0 < kB * T := mul_pos hkB hT
    rw [div_lt_div_iff₀ hkT hkT] at hdiv
    exact (mul_lt_mul_iff_of_pos_right hkT).mp hdiv
  · intro hB
    exact nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB

/-- Two writings of the exponent agree. -/
theorem exponent_eq_neg_beta_mul (B kB T : ℝ) :
    -(B / (kB * T)) = -((1 / (kB * T)) * B) := by
  rw [one_div_mul_eq_div]

/-- The quantum yield is positive. -/
theorem quantumYield_pos {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    0 < quantumYield kr knr := by
  unfold quantumYield
  exact div_pos hkr (add_pos hkr hknr)

/-- The quantum yield is strictly below 1. -/
theorem quantumYield_lt_one {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    quantumYield kr knr < 1 := by
  unfold quantumYield
  have hden : 0 < kr + knr := add_pos hkr hknr
  rw [div_lt_one₀ hden]
  linarith

/-- A larger nonradiative rate gives a smaller quantum yield. -/
theorem quantumYield_lt_of_knr_lt {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 < knr₁)
    (h : knr₁ < knr₂) :
    quantumYield kr knr₂ < quantumYield kr knr₁ := by
  unfold quantumYield
  have hd₁ : 0 < kr + knr₁ := add_pos hkr hknr₁
  have hd₂ : 0 < kr + knr₂ := by linarith
  rw [div_lt_div_iff₀ hd₂ hd₁]
  exact mul_lt_mul_of_pos_left (by linarith) hkr

/-- Bidirectional criterion between the yield comparison and the nonradiative-rate comparison. -/
theorem quantumYield_lt_iff {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 < knr₁)
    (hknr₂ : 0 < knr₂) :
    quantumYield kr knr₂ < quantumYield kr knr₁ ↔ knr₁ < knr₂ := by
  constructor
  · intro h
    unfold quantumYield at h
    have hd₁ : 0 < kr + knr₁ := add_pos hkr hknr₁
    have hd₂ : 0 < kr + knr₂ := add_pos hkr hknr₂
    rw [div_lt_div_iff₀ hd₂ hd₁] at h
    have h' : kr + knr₁ < kr + knr₂ := (mul_lt_mul_iff_of_pos_left hkr).mp h
    linarith
  · intro h
    exact quantumYield_lt_of_knr_lt hkr hknr₁ h

/-- Equal nonradiative rates give equal quantum yields. -/
theorem quantumYield_eq_of_knr_eq {kr knr₁ knr₂ : ℝ} (h : knr₁ = knr₂) :
    quantumYield kr knr₁ = quantumYield kr knr₂ := by
  rw [h]

/-- Two-channel decomposition identity `Φ + knr/(kr+knr) = 1`. -/
theorem quantumYield_add_nonradiativeFraction {kr knr : ℝ} (hne : kr + knr ≠ 0) :
    quantumYield kr knr + knr / (kr + knr) = 1 := by
  unfold quantumYield
  have h : kr / (kr + knr) + knr / (kr + knr) = (kr + knr) / (kr + knr) := by
    rw [← add_div]
  rw [h, div_self hne]

end RACI

/-
  Left interface copy — certificate layer of theory TH-000010 "Restricted Access to Conical
  Intersection Mechanism" (RACI), version 3, submission `sub_07e79259aed16114d790d8bd`, repo commit
  8a87771f895f4c9be13f44555a4614ed282d15cb, primary declaration `RACI.raci_mechanism`.

  Verbatim copies (same names, same signatures, same proof bodies) of the accepted artifact's
  `Proofs/Checks.lean` (unit constants, concrete checks, necessity checks `RACI.hypothesis_Anr_pos_essential`,
  `RACI.hypothesis_kr_pos_essential`, `RACI.hypothesis_T_pos_essential`) and `Statements.lean`
  (`RACI.raci_mechanism`, `RACI.yield_gt_iff_barrier_gt`, `RACI.raci_mechanism_of_constants`,
  `RACI.raci_mechanism_of_shared`, `RACI.raci_mechanism_ofRaw`, `RACI.unitShared`,
  `RACI.raci_mechanism_unit_witness`, `RACI.nonradiativeRate_eq_prefactor_mul_boltzmannWeight`).
  These definitions share only the earlier declarations of this module.
-/


namespace RACI

open ChemLean.Kernel

/--
【中文】单位归一化的 kernel 常数实例（$R=F=k_B=N_A=e=h=c=1$）。它只用于构造非空见证与具体检查，
不声称任何物理常数的数值。

[English] A unit-normalized kernel constants instance ($R=F=k_B=N_A=e=h=c=1$). It is used only to build
non-vacuity witnesses and concrete checks, and claims no numerical value for any physical constant.
-/
def unitConstants : PhysicalConstants := {
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num
}

/--
【中文】具体检查：$A_{nr}=k_B=T=1$ 时，势垒从 $B=0$ 升到 $B=1$ 使 $k_{nr}$ 严格下降
（$\exp(-1)<\exp(0)$）。这是主结论在具体点上的取值，不是定义恒等式。

[English] Concrete check: for $A_{nr}=k_B=T=1$, raising the barrier from $B=0$ to $B=1$ strictly lowers
$k_{nr}$ ($\exp(-1)<\exp(0)$). This is the main conclusion evaluated at concrete points, not a definitional
identity.
-/
theorem check_rate_strict_unit :
    nonradiativeRate 1 1 1 1 < nonradiativeRate 1 0 1 1 :=
  nonradiativeRate_lt_of_barrier_lt one_pos one_pos one_pos zero_lt_one

/--
【中文】具体检查：同一具体模型上量子产额严格上升。

[English] Concrete check: on the same concrete model the quantum yield strictly increases.
-/
theorem check_yield_strict_unit :
    quantumYield 1 (nonradiativeRate 1 0 1 1) < quantumYield 1 (nonradiativeRate 1 1 1 1) :=
  quantumYield_lt_of_knr_lt one_pos (nonradiativeRate_pos one_pos) check_rate_strict_unit

/--
【中文】具体检查：聚集相（$B=1$）的量子产额落在 $(0,1)$ 内。

[English] Concrete check: the quantum yield of the aggregate state ($B=1$) lies in $(0,1)$.
-/
theorem check_yield_bounds_unit :
    0 < quantumYield 1 (nonradiativeRate 1 1 1 1) ∧
    quantumYield 1 (nonradiativeRate 1 1 1 1) < 1 :=
  ⟨quantumYield_pos one_pos (nonradiativeRate_pos one_pos),
   quantumYield_lt_one one_pos (nonradiativeRate_pos one_pos)⟩

/--
【中文】假设必要性：若去掉 $A_{nr}>0$（取 $A_{nr}=0$），则两个势垒给出相同的 $k_{nr}=0$ 与相同的 $\Phi$，
主结论的严格性失效。因此 $A_{nr}>0$ 作为显式假设保留，并记入 `report.json.premise_gaps`。

[English] Hypothesis necessity: without $A_{nr}>0$ (take $A_{nr}=0$) both barriers give the same $k_{nr}=0$ and
the same $\Phi$, so the strictness of the main conclusion fails. Hence $A_{nr}>0$ is kept as an explicit
hypothesis and recorded in `report.json.premise_gaps`.
-/
theorem hypothesis_Anr_pos_essential (kr B₁ B₂ kB T : ℝ) :
    nonradiativeRate 0 B₁ kB T = nonradiativeRate 0 B₂ kB T ∧
    quantumYield kr (nonradiativeRate 0 B₁ kB T) = quantumYield kr (nonradiativeRate 0 B₂ kB T) := by
  have h : nonradiativeRate 0 B₁ kB T = nonradiativeRate 0 B₂ kB T := by
    unfold nonradiativeRate
    simp
  exact ⟨h, by rw [h]⟩

/--
【中文】假设必要性：若去掉 $k_r>0$（取 $k_r=0$），则 $\Phi=0$ 与 $k_{nr}$ 无关，严格上升失效。

[English] Hypothesis necessity: without $k_r>0$ (take $k_r=0$) one has $\Phi=0$ independently of $k_{nr}$, so
the strict increase fails.
-/
theorem hypothesis_kr_pos_essential (knr₁ knr₂ : ℝ) :
    quantumYield 0 knr₁ = quantumYield 0 knr₂ := by
  unfold quantumYield
  simp

/--
【中文】假设必要性：若温度为负（取 $k_B=1$、$T=-1$），则 $k_{nr}=\exp(B)$ 随势垒上升，主结论方向反转。
因此 $T>0$（绝对温标）作为显式假设保留，并记入 `report.json.premise_gaps`。

[English] Hypothesis necessity: for a negative temperature (take $k_B=1$, $T=-1$) one gets
$k_{nr}=\exp(B)$, which increases with the barrier, so the direction of the main conclusion is reversed.
Hence $T>0$ (absolute temperature) is kept as an explicit hypothesis and recorded in
`report.json.premise_gaps`.
-/
theorem hypothesis_T_pos_essential :
    nonradiativeRate 1 0 1 (-1) < nonradiativeRate 1 1 1 (-1) := by
  unfold nonradiativeRate
  have h₁ : (0 : ℝ) / (1 * (-1)) = 0 := by norm_num
  have h₂ : (1 : ℝ) / (1 * (-1)) = -1 := by norm_num
  rw [h₁, h₂, neg_zero, neg_neg]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr zero_lt_one) one_pos

/--
【中文】**主定理（锥形交叉受限可达机制）。** 设溶液相与聚集相共享正辐射速率 $k_r$、非辐射前因子
$A_{nr}$、温度 $T$ 与 Boltzmann 常数 $k_B$，非辐射速率 $k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$，
量子产额 $\Phi=k_r/(k_r+k_{nr})$。若聚集相的可达势垒严格更大（$B_{\mathrm{sol}}<B_{\mathrm{agg}}$），
则聚集相的 $k_{nr}$ 严格更小、$\Phi$ 严格更大。结论以受限可达机制与所列参数固定为前提；势垒升高本身是
输入假设，本工件不声称聚集必然提高势垒。

[English] **Primary theorem (restricted access to conical intersection mechanism).** Let the solution state and
the aggregate state share the positive radiative rate $k_r$, the nonradiative prefactor $A_{nr}$, the
temperature $T$ and the Boltzmann constant $k_B$, with nonradiative rate
$k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$ and quantum yield $\Phi=k_r/(k_r+k_{nr})$. If the aggregate
has a strictly larger access barrier ($B_{\mathrm{sol}}<B_{\mathrm{agg}}$), then its $k_{nr}$ is strictly
smaller and its $\Phi$ strictly larger. The conclusion is conditional on the restricted-access mechanism and on
holding the listed parameters fixed; the barrier increase itself is an input hypothesis, and this artifact does
not claim that aggregation necessarily raises the barrier.
-/
theorem raci_mechanism (kr Anr kB T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) (hB : Bsol < Bagg) :
    nonradiativeRate Anr Bagg kB T < nonradiativeRate Anr Bsol kB T ∧
    quantumYield kr (nonradiativeRate Anr Bsol kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg kB T) :=
  ⟨nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB,
   quantumYield_lt_of_knr_lt hkr (nonradiativeRate_pos hAnr)
     (nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB)⟩

/--
【中文】双向判据：在共享参数固定且 $k_r>0$、$A_{nr}>0$、$k_B>0$、$T>0$ 下，
$\Phi_{\mathrm{sol}}<\Phi_{\mathrm{agg}}$ 当且仅当 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$。因此“聚集相量子产额
更高”与“聚集相可达势垒更高”在该模型内是同一件事，不存在额外的隐藏前提。

[English] Bidirectional criterion: with the shared parameters fixed and $k_r>0$, $A_{nr}>0$, $k_B>0$, $T>0$,
one has $\Phi_{\mathrm{sol}}<\Phi_{\mathrm{agg}}$ if and only if
$B_{\mathrm{sol}}<B_{\mathrm{agg}}$. Hence "the aggregate has the higher quantum yield" and "the aggregate has
the higher access barrier" are the same statement inside this model, with no extra hidden premise.
-/
theorem yield_gt_iff_barrier_gt (kr Anr kB T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) :
    quantumYield kr (nonradiativeRate Anr Bsol kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg kB T) ↔ Bsol < Bagg := by
  rw [quantumYield_lt_iff hkr (nonradiativeRate_pos hAnr) (nonradiativeRate_pos hAnr)]
  exact nonradiativeRate_lt_iff hAnr hkB hT

/--
【中文】kernel 常数实例化：把 Boltzmann 常数取为 kernel `ChemLean.Kernel.PhysicalConstants` 的字段
`kB`（其正性由字段 `kB_pos` 给出），其余假设与主定理相同。

[English] Kernel constants instantiation: the Boltzmann constant is taken to be the field `kB` of the kernel
`ChemLean.Kernel.PhysicalConstants` (its positivity is supplied by the field `kB_pos`); all other hypotheses
are those of the primary theorem.
-/
theorem raci_mechanism_of_constants (C : PhysicalConstants) (kr Anr T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) (hB : Bsol < Bagg) :
    nonradiativeRate Anr Bagg C.kB T < nonradiativeRate Anr Bsol C.kB T ∧
    quantumYield kr (nonradiativeRate Anr Bsol C.kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg C.kB T) :=
  raci_mechanism kr Anr C.kB T Bsol Bagg hkr hAnr C.kB_pos hT hB

/--
【中文】共享参数组实例化：对任意 `M : RACI.SharedParams`（溶液相与聚集相共享 $k_r$、$A_{nr}$、$T$、$k_B$），
若 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$，则 `M.rate Bagg < M.rate Bsol` 且
`M.yieldAt Bsol < M.yieldAt Bagg`。

[English] Shared parameter group instantiation: for any `M : RACI.SharedParams` (the solution and aggregate
states share $k_r$, $A_{nr}$, $T$ and $k_B$), if $B_{\mathrm{sol}}<B_{\mathrm{agg}}$ then
`M.rate Bagg < M.rate Bsol` and `M.yieldAt Bsol < M.yieldAt Bagg`.
-/
theorem raci_mechanism_of_shared (M : SharedParams) {Bsol Bagg : ℝ} (hB : Bsol < Bagg) :
    M.rate Bagg < M.rate Bsol ∧ M.yieldAt Bsol < M.yieldAt Bagg :=
  raci_mechanism M.kr M.Anr M.kB M.T Bsol Bagg M.kr_pos M.Anr_pos M.kB_pos M.T_pos hB

/--
【中文】解包形式的实例化：由显式假设 $k_r>0$、$A_{nr}>0$、$T>0$ 与 kernel 常数 `C` 构造参数组，
得到与主定理相同的两条结论。结合 `SharedParams.ofRaw_fields`，结构字段不隐藏任何前提。

[English] Unpacked instantiation: from the explicit hypotheses $k_r>0$, $A_{nr}>0$, $T>0$ and the kernel
constants `C`, build the parameter group and obtain the same two conclusions as the primary theorem. Together
with `SharedParams.ofRaw_fields`, the structure fields hide no premise.
-/
theorem raci_mechanism_ofRaw (C : PhysicalConstants) (kr Anr T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) (hB : Bsol < Bagg) :
    (SharedParams.ofRaw C kr Anr T hkr hAnr hT).rate Bagg <
      (SharedParams.ofRaw C kr Anr T hkr hAnr hT).rate Bsol ∧
    (SharedParams.ofRaw C kr Anr T hkr hAnr hT).yieldAt Bsol <
      (SharedParams.ofRaw C kr Anr T hkr hAnr hT).yieldAt Bagg :=
  raci_mechanism_of_shared (SharedParams.ofRaw C kr Anr T hkr hAnr hT) hB

/--
【中文】单位归一化的共享参数组（$k_r=A_{nr}=T=1$，$k_B$ 取自 `RACI.unitConstants`）。仅用于非空见证。

[English] A unit-normalized shared parameter group ($k_r=A_{nr}=T=1$, $k_B$ from `RACI.unitConstants`). Used
only for the non-vacuity witness.
-/
def unitShared : SharedParams := SharedParams.ofRaw unitConstants 1 1 1 one_pos one_pos one_pos

/--
【中文】非空见证：主定理在具体参数组 `RACI.unitShared` 上实例化，势垒取 $B_{\mathrm{sol}}=0$、
$B_{\mathrm{agg}}=1$。因此主定理的假设类非空，结论不是空洞真命题。

[English] Non-vacuity witness: the primary theorem instantiates on the concrete parameter group
`RACI.unitShared` with barriers $B_{\mathrm{sol}}=0$ and $B_{\mathrm{agg}}=1$. Hence the hypothesis class of
the primary theorem is nonempty and the conclusion is not vacuously true.
-/
theorem raci_mechanism_unit_witness :
    unitShared.rate 1 < unitShared.rate 0 ∧ unitShared.yieldAt 0 < unitShared.yieldAt 1 :=
  raci_mechanism_of_shared unitShared zero_lt_one

/--
【中文】与 kernel 统计力学接口的数学恒等式：卡片的非辐射速率等于前因子 $A_{nr}$ 乘以单能级 kernel 系综
`RACI.accessEnsemble`（能级 $B_{\mathrm{access}}$、简并度 1、$\beta=1/(k_BT)$）的
`DiscreteEnsemble.boltzmannWeight`。该式只说明指数因子与 kernel 的 Boltzmann 权重形式相同，
不声称可达势垒是某个正则系综的微观能级，也不引入任何物理桥前提。

[English] Mathematical identity with the kernel statistical-mechanics interface: the card's nonradiative rate
equals the prefactor $A_{nr}$ times the `DiscreteEnsemble.boltzmannWeight` of the single-level kernel ensemble
`RACI.accessEnsemble` (level $B_{\mathrm{access}}$, degeneracy 1, $\beta=1/(k_BT)$). The identity only says
that the exponential factor has the same form as the kernel Boltzmann weight; it does not claim that the access
barrier is a microstate energy of some canonical ensemble, and it introduces no physical bridge premise.
-/
theorem nonradiativeRate_eq_prefactor_mul_boltzmannWeight (Anr B : ℝ) (C : PhysicalConstants) (T : ℝ)
    (hT : 0 < T) :
    nonradiativeRate Anr B C.kB T = Anr * (accessEnsemble C T B hT).boltzmannWeight () := by
  have hbeta : (1 / (C.kB * T)) * B = B / (C.kB * T) := one_div_mul_eq_div (C.kB * T) B
  have hdeg : (accessEnsemble C T B hT).degeneracy () = 1 := rfl
  have hbet : (accessEnsemble C T B hT).beta = 1 / (C.kB * T) := rfl
  have hen : (accessEnsemble C T B hT).energy () = B := rfl
  unfold nonradiativeRate ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight
  rw [hdeg, hbet, hen, hbeta, one_mul]



end RACI

/-
  Right interface copy — theory TH-000101 "Kramers–Kronig Causal Optical-Response Relations" (KKR),
  version 3, submission `sub_750224b48ef20fea4fc9a82f`, repo commit
  4f9b8efc5d5180b746ef1b6584218a6abee1a203.

  The declarations below are verbatim copies (same names, same signatures, same bodies) of the accepted
  artifact's `Definitions.lean` (structures, principal-value conventions, integrands, truncations) plus the two
  lemma-layer declarations of `Statements.lean` (`RightInterface.dispersion_determined_by_absorption`,
  `RightInterface.finite_band_truncation_residual`).  Nothing is renamed or altered.  The remaining certificate layer
  (`RightInterface.kramers_kronig_of_causalDatum` and the necessity checks) is copied verbatim in `RightTheory.Interfaces`.
-/






open MeasureTheory intervalIntegral Complex Filter

