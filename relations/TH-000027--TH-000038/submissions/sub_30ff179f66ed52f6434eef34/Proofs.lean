/-
  ChemRelation — proofs for the relation between
  TH-000027 (Fluorescence-Phosphorescence, `FluorPhos`) and
  TH-000038 (Stern–Volmer Quenching, `SternVolmer`).

  Structure of the development:

  1. Positivity and evaluation of the enlarged S₁ rate
     `quenchedS1Rate L kq q = L.s1Total + kq*q`.
  2. The left quenched fluorescence yield is `k_F/(K+k_q q)` and its ratio to
     the unquenched yield is `(K+k_q q)/K`.
  3. That ratio is exactly `SternVolmer.sternVolmerRatio L.s1Total kq q`; under
     the explicit bridge `k0 = L.s1Total` this is the right card's `I0/I`.
  4. The same enlargement multiplies both the fluorescence and the
     phosphorescence yield by the surviving fraction `K/(K+k_q q)`, so the
     left card's headline ratio `Φ_P/Φ_F` is unchanged by purely dynamic
     quenching.
  5. Bridge necessity: the naive identification `k0 = k_F` fails concretely;
     Stern–Volmer data do not determine `Φ_P`; and the fluorescence yield alone
     does not determine the Stern–Volmer slope.

  No forbidden proof construct is used; all theorems are closed proofs.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

/-! ### 1. The enlarged S₁ rate -/

/-- `L.s1Total` 非零（中文）：由 `L.s1Total_pos` 得到 S₁ 总衰变率不为零。
    `L.s1Total` is nonzero, from `L.s1Total_pos`. -/
theorem s1Total_ne_zero (L : FluorPhos.LevelScheme) : L.s1Total ≠ 0 := by
  have h : 0 < L.s1Total := by
    simpa [FluorPhos.LevelScheme.s1Total] using L.s1Total_pos
  exact ne_of_gt h

/-- 猝灭后的 S₁ 总速率严格为正（中文）：$k_q\ge0$ 与 $q\ge0$ 时
$K(q)=K+k_q q>0$。
    The quenched S₁ total rate is strictly positive: for $k_q\ge0$ and
    $q\ge0$, $K(q)=K+k_q q>0$. -/
theorem quenchedS1Rate_pos (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    0 < quenchedS1Rate L kq q := by
  unfold quenchedS1Rate
  have hK : 0 < L.s1Total := by
    simpa [FluorPhos.LevelScheme.s1Total] using L.s1Total_pos
  have hmul : 0 ≤ kq * q := mul_nonneg hkq hq
  linarith

/-- 猝灭后的 S₁ 总速率的展开式（中文）：
$K(q)=k_F+k_{ISC}+k_{IC}+k_q q$。
    Unfolded quenched S₁ total rate:
    $K(q)=k_F+k_{ISC}+k_{IC}+k_q q$. -/
theorem quenchedS1Rate_eq (L : FluorPhos.LevelScheme) (kq q : ℝ) :
    quenchedS1Rate L kq q = L.kF + L.kISC + L.kIC + kq * q := rfl

/-- 猝灭后 S₁ 总速率的非零性（中文）。
    Nonvanishing of the quenched S₁ total rate. -/
theorem quenchedS1Rate_ne_zero (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    quenchedS1Rate L kq q ≠ 0 :=
  ne_of_gt (quenchedS1Rate_pos L kq q hkq hq)

/-! ### 2. The quenched fluorescence yield and its ratio -/

/-- 猝灭后荧光产率的展开式（中文）：$k_F/(K+k_q q)$。
    Unfolded quenched fluorescence yield: $k_F/(K+k_q q)$. -/
theorem quenchedFluorescenceYield_eq (L : FluorPhos.LevelScheme) (kq q : ℝ) :
    quenchedFluorescenceYield L kq q =
      L.kF / (L.kF + L.kISC + L.kIC + kq * q) := rfl

/-- 猝灭后荧光产率为正（中文）。
    The quenched fluorescence yield is positive. -/
theorem quenchedFluorescenceYield_pos (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    0 < quenchedFluorescenceYield L kq q := by
  unfold quenchedFluorescenceYield
  exact div_pos L.kF_pos (quenchedS1Rate_pos L kq q hkq hq)

/-- 零猝灭剂处荧光产率不变（中文）：$\Phi_F(0)=\Phi_F$。
    At zero quencher the fluorescence yield is unchanged:
    $\Phi_F(0)=\Phi_F$. -/
theorem quenchedFluorescenceYield_zero (L : FluorPhos.LevelScheme) (kq : ℝ) :
    quenchedFluorescenceYield L kq 0 = L.fluorescenceYield := by
  rw [quenchedFluorescenceYield_eq, FluorPhos.LevelScheme.fluorescenceYield_eq]
  simp

/-- 猝灭后荧光产率的公共缩放律（中文）：
$\Phi_F(q)=\Phi_F\cdot K/(K+k_q q)$。
    Common scaling law of the quenched fluorescence yield:
    $\Phi_F(q)=\Phi_F\cdot K/(K+k_q q)$. -/
theorem quenchedFluorescenceYield_eq_scale (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    quenchedFluorescenceYield L kq q =
      L.fluorescenceYield * survivingS1Fraction L kq q := by
  unfold quenchedFluorescenceYield survivingS1Fraction quenchedS1Rate
  rw [FluorPhos.LevelScheme.fluorescenceYield_eq]
  simp only [FluorPhos.LevelScheme.s1Total]
  have hK : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  have hKq : L.kF + L.kISC + L.kIC + kq * q ≠ 0 := by
    have h := quenchedS1Rate_ne_zero L kq q hkq hq
    simpa [quenchedS1Rate, FluorPhos.LevelScheme.s1Total] using h
  have hF : L.kF ≠ 0 := ne_of_gt L.kF_pos
  field_simp

/-- 未猝灭/猝灭荧光产率之比（中文）：
$\Phi_F(0)/\Phi_F(q)=(K+k_q q)/K$。
    Ratio of the unquenched to the quenched fluorescence yield:
    $\Phi_F(0)/\Phi_F(q)=(K+k_q q)/K$. -/
theorem quenchedYieldRatio_eq (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    quenchedYieldRatio L kq q = (L.s1Total + kq * q) / L.s1Total := by
  unfold quenchedYieldRatio quenchedFluorescenceYield quenchedS1Rate
  rw [FluorPhos.LevelScheme.fluorescenceYield_eq]
  simp only [FluorPhos.LevelScheme.s1Total]
  have hK : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  have hKq : L.kF + L.kISC + L.kIC + kq * q ≠ 0 := by
    have h := quenchedS1Rate_ne_zero L kq q hkq hq
    simpa [quenchedS1Rate, FluorPhos.LevelScheme.s1Total] using h
  have hF : L.kF ≠ 0 := ne_of_gt L.kF_pos
  field_simp

/-- 荧光产率比等于右端 Stern–Volmer 比值（中文）：
在 $k_0=K$ 的识别下，
$\Phi_F(0)/\Phi_F(q)=$ `SternVolmer.sternVolmerRatio K kq q`。
    The fluorescence-yield ratio equals the right Stern–Volmer ratio: under
    the identification $k_0=K$,
    $\Phi_F(0)/\Phi_F(q)=$ `SternVolmer.sternVolmerRatio K kq q`. -/
theorem quenchedYieldRatio_eq_sternVolmer (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    quenchedYieldRatio L kq q = SternVolmer.sternVolmerRatio L.s1Total kq q := by
  rw [quenchedYieldRatio_eq L kq q hkq hq]
  rfl

/-- 荧光产率比的仿射形式（中文）：
$\Phi_F(0)/\Phi_F(q)=1+(k_q/K)\,q$，即 Stern–Volmer 直线。
    Affine form of the fluorescence-yield ratio:
    $\Phi_F(0)/\Phi_F(q)=1+(k_q/K)\,q$, the Stern–Volmer line. -/
theorem quenchedYieldRatio_eq_one_add (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    quenchedYieldRatio L kq q = 1 + (kq / L.s1Total) * q := by
  rw [quenchedYieldRatio_eq L kq q hkq hq]
  have hK : L.s1Total ≠ 0 := s1Total_ne_zero L
  field_simp

/-- 零猝灭剂处的荧光产率比（中文）：$\Phi_F(0)/\Phi_F(0)=1$。
    Fluorescence-yield ratio at zero quencher: $\Phi_F(0)/\Phi_F(0)=1$. -/
theorem quenchedYieldRatio_zero (L : FluorPhos.LevelScheme) (kq : ℝ)
    (hkq : 0 ≤ kq) :
    quenchedYieldRatio L kq 0 = 1 := by
  rw [quenchedYieldRatio_eq L kq 0 hkq (le_refl 0)]
  have hK : L.s1Total ≠ 0 := s1Total_ne_zero L
  field_simp [hK]
  simp

/-- 荧光产率比关于非负浓度的严格单调性（中文）：若 $k_q>0$，则
$0\le q_1<q_2$ 时 $\Phi_F(0)/\Phi_F(q_1)<\Phi_F(0)/\Phi_F(q_2)$。
    Strict monotonicity of the fluorescence-yield ratio on nonnegative
    concentrations: for $k_q>0$ and $0\le q_1<q_2$,
    $\Phi_F(0)/\Phi_F(q_1)<\Phi_F(0)/\Phi_F(q_2)$. -/
theorem quenchedYieldRatio_strictMono_nonneg (L : FluorPhos.LevelScheme) (kq : ℝ)
    (hkq : 0 < kq) {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (h12 : q1 < q2) :
    quenchedYieldRatio L kq q1 < quenchedYieldRatio L kq q2 := by
  have hq2 : 0 ≤ q2 := le_trans hq1 (le_of_lt h12)
  rw [quenchedYieldRatio_eq_one_add L kq q1 (le_of_lt hkq) hq1,
    quenchedYieldRatio_eq_one_add L kq q2 (le_of_lt hkq) hq2]
  have hKpos : 0 < L.s1Total := by
    simpa [FluorPhos.LevelScheme.s1Total] using L.s1Total_pos
  have hcoef : 0 < kq / L.s1Total := div_pos hkq hKpos
  have hmul := mul_lt_mul_of_pos_left h12 hcoef
  linarith

/-! ### 3. The bridge and the right card's ratio -/

/-- 桥下 $k_0\ne0$（中文）：$k_0=K>0$。
    Under the bridge $k_0\ne0$: $k_0=K>0$. -/
theorem bridge_k0_ne_zero (L : FluorPhos.LevelScheme) (B : QuenchingBridge L) :
    B.k0 ≠ 0 := by
  rw [B.k0_eq]
  exact s1Total_ne_zero L

/-- 桥下的一致性（中文）：在桥 `B` 下，右端 Stern–Volmer 比值等于左端
未猝灭/猝灭荧光产率之比。
    Bridge agreement: under `B`, the right Stern–Volmer ratio equals the left
    unquenched/quenched fluorescence-yield ratio. -/
theorem bridge_agreement (L : FluorPhos.LevelScheme) (B : QuenchingBridge L) :
    SternVolmer.sternVolmerRatio B.k0 B.kq B.q = quenchedYieldRatio L B.kq B.q := by
  rw [B.k0_eq]
  exact (quenchedYieldRatio_eq_sternVolmer L B.kq B.q B.kq_nonneg B.q_nonneg).symm

/-- 右端常数等于左端速率表达式（中文）：
$K_{SV}=k_q/(k_F+k_{ISC}+k_{IC})$。
    The right constant in terms of the left rates:
    $K_{SV}=k_q/(k_F+k_{ISC}+k_{IC})$. -/
theorem bridge_constant_eq (L : FluorPhos.LevelScheme) (B : QuenchingBridge L) :
    SternVolmer.sternVolmerConstant B.k0 B.kq =
      B.kq / (L.kF + L.kISC + L.kIC) := by
  rw [B.k0_eq]
  rfl

/-! ### 4. What the quencher does to the left yields -/

/-- 猝灭后磷光产率的展开式（中文）：
$(k_{ISC}/(K+k_q q))(k_P/(k_P+k_{NR}))$。
    Unfolded quenched phosphorescence yield:
    $(k_{ISC}/(K+k_q q))(k_P/(k_P+k_{NR}))$. -/
theorem quenchedPhosphorescenceYield_eq (L : FluorPhos.LevelScheme) (kq q : ℝ) :
    quenchedPhosphorescenceYield L kq q =
      (L.kISC / (L.kF + L.kISC + L.kIC + kq * q)) *
        (L.kP / (L.kP + L.kNR)) := rfl

/-- 猝灭后磷光产率的同一公共缩放律（中文）：
$\Phi_P(q)=\Phi_P\cdot K/(K+k_q q)$。
    The same common scaling law for the quenched phosphorescence yield:
    $\Phi_P(q)=\Phi_P\cdot K/(K+k_q q)$. -/
theorem quenchedPhosphorescenceYield_eq_scale (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    quenchedPhosphorescenceYield L kq q =
      L.phosphorescenceYield * survivingS1Fraction L kq q := by
  unfold quenchedPhosphorescenceYield survivingS1Fraction quenchedS1Rate
  rw [FluorPhos.LevelScheme.phosphorescenceYield_eq]
  simp only [FluorPhos.LevelScheme.s1Total]
  have hK : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  have hKq : L.kF + L.kISC + L.kIC + kq * q ≠ 0 := by
    have h := quenchedS1Rate_ne_zero L kq q hkq hq
    simpa [quenchedS1Rate, FluorPhos.LevelScheme.s1Total] using h
  have hT : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  field_simp

/-- 动态猝灭不改变磷光/荧光产率比（中文）：
$\Phi_P(q)/\Phi_F(q)=\Phi_P/\Phi_F$。因此左端卡片的标志性比值对
纯动态猝灭不变，而 Stern–Volmer 测量的是两个产率的公共缩放因子。
    Dynamic quenching leaves the phosphorescence/fluorescence yield ratio
    unchanged: $\Phi_P(q)/\Phi_F(q)=\Phi_P/\Phi_F$.  The left card's headline
    ratio is therefore invariant under purely dynamic quenching, while
    Stern–Volmer measures the common scaling factor of both yields. -/
theorem quenchedPhosphorescenceRatio_eq (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    quenchedPhosphorescenceRatio L kq q =
      L.phosphorescenceYield / L.fluorescenceYield := by
  unfold quenchedPhosphorescenceRatio quenchedPhosphorescenceYield
    quenchedFluorescenceYield quenchedS1Rate
  rw [FluorPhos.LevelScheme.phosphorescenceYield_eq,
    FluorPhos.LevelScheme.fluorescenceYield_eq]
  simp only [FluorPhos.LevelScheme.s1Total]
  have hK : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  have hKq : L.kF + L.kISC + L.kIC + kq * q ≠ 0 := by
    have h := quenchedS1Rate_ne_zero L kq q hkq hq
    simpa [quenchedS1Rate, FluorPhos.LevelScheme.s1Total] using h
  have hF : L.kF ≠ 0 := ne_of_gt L.kF_pos
  have hT : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  field_simp

/-- Stern–Volmer 比值与存活 S₁ 分数互为倒数（中文）：
$I_0/I\cdot K/(K+k_q q)=1$。
    Stern–Volmer ratio and surviving S₁ fraction are reciprocal:
    $I_0/I\cdot K/(K+k_q q)=1$. -/
theorem sternVolmerRatio_mul_survivingS1Fraction (L : FluorPhos.LevelScheme)
    (kq q : ℝ) (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    SternVolmer.sternVolmerRatio L.s1Total kq q * survivingS1Fraction L kq q = 1 := by
  unfold SternVolmer.sternVolmerRatio SternVolmer.totalDecayRate
    survivingS1Fraction quenchedS1Rate
  simp only [FluorPhos.LevelScheme.s1Total]
  have hK : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  have hKq : L.kF + L.kISC + L.kIC + kq * q ≠ 0 := by
    have h := quenchedS1Rate_ne_zero L kq q hkq hq
    simpa [quenchedS1Rate, FluorPhos.LevelScheme.s1Total] using h
  field_simp

/-! ### 5. Bridge necessity and distinguishability -/

/-- 朴素 $k_0=k_F$ 桥的具体失效（中文）：方案 A 在 $k_q=2$、$q=3$ 处，
若把右端本征速率误取为 $k_F=1$，Stern–Volmer 比值为 $7$；而左端
未猝灭/猝灭荧光产率之比为 $5/2$（因 $K=4$）。差值来自被遗漏的
$k_{ISC}+k_{IC}=3$。
    Concrete failure of the naive bridge $k_0=k_F$: for scheme A at $k_q=2$,
    $q=3$, taking the right intrinsic rate as $k_F=1$ gives the Stern–Volmer
    ratio $7$, whereas the left unquenched/quenched fluorescence-yield ratio is
    $5/2$ (because $K=4$).  The discrepancy is exactly the omitted
    $k_{ISC}+k_{IC}=3$. -/
theorem naive_k0_eq_kF_fails :
    SternVolmer.sternVolmerRatio schemeA.kF 2 3 ≠ quenchedYieldRatio schemeA 2 3 := by
  norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate,
    quenchedYieldRatio, quenchedFluorescenceYield, quenchedS1Rate,
    FluorPhos.LevelScheme.fluorescenceYield, FluorPhos.branchingRatio,
    FluorPhos.LevelScheme.s1Total, schemeA]

/-- Stern–Volmer 数据不能确定磷光产率（中文）：方案 A 与方案 C 共享全部 S₁
数据（因此对任意非负 $k_q,q$ 给出相同的 $$\Phi_F(0)/\Phi_F(q)$$），但
$\Phi_P=1/8$ 与 $1/16$ 不同。因此“由 Stern–Volmer 数据推出磷光产率”不是本关系
的结论，也不可能由右端接口单独得到。
    Stern–Volmer data do not determine the phosphorescence yield: schemes A
    and C share all S₁ data (hence give the same
    $\Phi_F(0)/\Phi_F(q)$ for every nonnegative $k_q,q$), but have
    $\Phi_P=1/8$ versus $1/16$.  Thus 'derive the phosphorescence yield from
    Stern–Volmer data' is not a consequence of this relation and cannot be
    obtained from the right interface alone. -/
theorem phosphorescence_not_determined_by_sv :
    schemeA.s1Total = schemeC.s1Total ∧
      (∀ (kq q : ℝ), 0 ≤ kq → 0 ≤ q →
        quenchedYieldRatio schemeA kq q = quenchedYieldRatio schemeC kq q) ∧
      schemeA.phosphorescenceYield ≠ schemeC.phosphorescenceYield := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [schemeA, schemeC, FluorPhos.LevelScheme.s1Total]
  · intro kq q hkq hq
    rw [quenchedYieldRatio_eq schemeA kq q hkq hq,
      quenchedYieldRatio_eq schemeC kq q hkq hq]
    norm_num [schemeA, schemeC, FluorPhos.LevelScheme.s1Total]
  · norm_num [schemeA, schemeC, FluorPhos.LevelScheme.phosphorescenceYield,
      FluorPhos.LevelScheme.intersystemCrossingYield,
      FluorPhos.LevelScheme.tripletPhosphorescenceBranching,
      FluorPhos.branchingRatio, FluorPhos.LevelScheme.s1Total,
      FluorPhos.LevelScheme.t1Total]

/-- 荧光产率本身不足以确定 Stern–Volmer 斜率（中文）：方案 D 与方案 E 的
$\Phi_F=1/2$，但 $K_{SV}=1/2$ 与 $1/4$（取 $k_q=1$）。因此桥必须使用
S₁ 总速率 $K$ 而不是单独的 $\Phi_F$。
    The fluorescence yield alone is insufficient to determine the
    Stern–Volmer slope: schemes D and E both have $\Phi_F=1/2$, but
    $K_{SV}=1/2$ versus $1/4$ at $k_q=1$.  The bridge must therefore use the
    total S₁ rate $K$, not $\Phi_F$ alone. -/
theorem fluorescence_yield_insufficient_for_sv :
    schemeD.fluorescenceYield = schemeE.fluorescenceYield ∧
      SternVolmer.sternVolmerConstant schemeD.s1Total 1 ≠
        SternVolmer.sternVolmerConstant schemeE.s1Total 1 := by
  constructor
  · rw [FluorPhos.LevelScheme.fluorescenceYield_eq,
      FluorPhos.LevelScheme.fluorescenceYield_eq]
    norm_num [schemeD, schemeE, FluorPhos.LevelScheme.s1Total]
  · norm_num [SternVolmer.sternVolmerConstant, schemeD, schemeE,
      FluorPhos.LevelScheme.s1Total]

end ChemRelation
