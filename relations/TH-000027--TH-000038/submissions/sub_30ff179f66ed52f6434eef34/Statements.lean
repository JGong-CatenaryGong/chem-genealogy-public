/-
  ChemRelation — main relation statements between

  * TH-000027 "荧光与磷光" (Fluorescence-Phosphorescence),
    `FluorPhos.LevelScheme.fluorescenceYield_eq` and the S₁ total rate
    $K=k_F+k_{ISC}+k_{IC}$, and
  * TH-000038 "Stern–Volmer 猝灭" (Stern–Volmer Quenching),
    `SternVolmer.sternVolmer_ratio_eq`:
    $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$, $K_{SV}=k_q/k_0$,

  under the explicit bridge `ChemRelation.QuenchingBridge`
  ($k_0=K$, purely dynamic quenching adds $k_q q$ to the S₁ total rate).

  ## What is and is not claimed

  The two accepted cards describe different models: a two-state S₁/T₁
  branching scheme without any quencher versus a single-fluorophore purely
  dynamic quenching model without triplet channels.  Neither card contains the
  other's parameters, and the left card explicitly excludes bimolecular
  quenching from its declared scheme.  What *is* proved here is a
  **conditional composition**:

  * if the Stern–Volmer intrinsic rate is the left S₁ total rate
    ($k_0=k_F+k_{ISC}+k_{IC}$) and the quencher only adds a pseudo-first-order
    channel $k_q q$ to that S₁ rate, then the right card's ratio $I_0/I$ is
    exactly the left unquenched/quenched fluorescence-yield ratio
    (`ChemRelation.Result`);
  * the same enlargement multiplies both $\Phi_F$ and $\Phi_P$ by the common
    surviving fraction $K/(K+k_q q)$, so the left card's headline ratio
    $\Phi_P/\Phi_F$ is unchanged by purely dynamic quenching
    (`ChemRelation.quenchedPhosphorescenceRatio_eq`);
  * the bridge is not optional: identifying $k_0$ with $k_F$ instead of $K$
    fails concretely (`ChemRelation.naive_k0_eq_kF_fails`), Stern–Volmer data
    do not determine $\Phi_P$ (`ChemRelation.phosphorescence_not_determined_by_sv`),
    and the fluorescence yield alone does not determine $K_{SV}$
    (`ChemRelation.fluorescence_yield_insufficient_for_sv`).

  No claim is made that either card implies the other unconditionally, that
  the two models are equivalent, or that static quenching, triplet quenching,
  delayed fluorescence or excited-state reactions are covered.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

/-- **主声明 `ChemRelation.Result`**（中文）：对每个左侧能级方案 `L` 与每个显式桥
`B : QuenchingBridge L`：
(1) 桥识别 $k_0=k_F+k_{ISC}+k_{IC}$；
(2) 右端卡片主恒等式 $I_0/I=1+K_{SV}q$；
(3) **条件组合**：右端 $I_0/I$ 等于左端未猝灭/猝灭荧光产率之比；
(4) 该比值等于 $(K+k_q q)/K$；
(5) $K_{SV}=k_q/(k_F+k_{ISC}+k_{IC})$；
(6) 猝灭荧光产率 $=k_F/(K+k_q q)$；
(7) 零猝灭剂处 $I_0/I=1$；
(8) 零猝灭剂处荧光产率回到 $\Phi_F$；
(9) 猝灭后磷光/荧光产率比仍等于 $\Phi_P/\Phi_F$；
(10) 猝灭荧光产率为正。
所有桥前提作为 `B` 的显式字段保留，不是全局公理。

**Main declaration `ChemRelation.Result`.** For every left level scheme `L` and
every explicit bridge `B : QuenchingBridge L`:
(1) the bridge identification $k_0=k_F+k_{ISC}+k_{IC}$;
(2) the right card's main identity $I_0/I=1+K_{SV}q$;
(3) **conditional composition**: the right $I_0/I$ equals the left
unquenched/quenched fluorescence-yield ratio;
(4) that ratio equals $(K+k_q q)/K$;
(5) $K_{SV}=k_q/(k_F+k_{ISC}+k_{IC})$;
(6) the quenched fluorescence yield is $k_F/(K+k_q q)$;
(7) at zero quencher $I_0/I=1$;
(8) at zero quencher the fluorescence yield returns to $\Phi_F$;
(9) the quenched phosphorescence/fluorescence yield ratio still equals
$\Phi_P/\Phi_F$;
(10) the quenched fluorescence yield is positive.
Every bridge premise is kept as an explicit field of `B`, not a global axiom. -/
theorem Result (L : FluorPhos.LevelScheme) (B : QuenchingBridge L) :
    (B.k0 = L.kF + L.kISC + L.kIC) ∧
      (SternVolmer.sternVolmerRatio B.k0 B.kq B.q
        = 1 + SternVolmer.sternVolmerConstant B.k0 B.kq * B.q) ∧
      (SternVolmer.sternVolmerRatio B.k0 B.kq B.q = quenchedYieldRatio L B.kq B.q) ∧
      (quenchedYieldRatio L B.kq B.q = (L.s1Total + B.kq * B.q) / L.s1Total) ∧
      (SternVolmer.sternVolmerConstant B.k0 B.kq
        = B.kq / (L.kF + L.kISC + L.kIC)) ∧
      (quenchedFluorescenceYield L B.kq B.q
        = L.kF / (L.kF + L.kISC + L.kIC + B.kq * B.q)) ∧
      (SternVolmer.sternVolmerRatio B.k0 B.kq 0 = 1) ∧
      (quenchedFluorescenceYield L B.kq 0 = L.fluorescenceYield) ∧
      (quenchedPhosphorescenceRatio L B.kq B.q
        = L.phosphorescenceYield / L.fluorescenceYield) ∧
      (0 < quenchedFluorescenceYield L B.kq B.q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [B.k0_eq]
    rfl
  · exact SternVolmer.sternVolmer_ratio_eq B.k0 B.kq B.q (bridge_k0_ne_zero L B)
  · exact bridge_agreement L B
  · exact quenchedYieldRatio_eq L B.kq B.q B.kq_nonneg B.q_nonneg
  · exact bridge_constant_eq L B
  · exact quenchedFluorescenceYield_eq L B.kq B.q
  · rw [B.k0_eq]
    exact SternVolmer.sternVolmer_intercept L.s1Total B.kq (s1Total_ne_zero L)
  · exact quenchedFluorescenceYield_zero L B.kq
  · exact quenchedPhosphorescenceRatio_eq L B.kq B.q B.kq_nonneg B.q_nonneg
  · exact quenchedFluorescenceYield_pos L B.kq B.q B.kq_nonneg B.q_nonneg

/-- **桥的必要性 / 可区分性**（中文）：组合不是无条件的。
(i) 存在方案与参数使朴素 $k_0=k_F$ 的 Stern–Volmer 比值不等于左端产率比；
(ii) Stern–Volmer 数据不能确定磷光产率：存在共享全部 S₁ 数据、因而共享全部
$I_0/I$ 值的两个方案，其 $\Phi_P$ 不同；
(iii) 荧光产率本身不足以确定 $K_{SV}$：存在 $\Phi_F$ 相同但 $K_{SV}$ 不同的两个方案。

**Bridge necessity / distinguishability.** The composition is not
unconditional.  (i) There are a scheme and parameters for which the naive
$k_0=k_F$ Stern–Volmer ratio differs from the left yield ratio; (ii)
Stern–Volmer data do not determine the phosphorescence yield: two schemes
sharing all S₁ data, hence all $I_0/I$ values, have different $\Phi_P$; (iii)
the fluorescence yield alone does not determine $K_{SV}$: two schemes with the
same $\Phi_F$ have different $K_{SV}$. -/
theorem bridge_necessity :
    (∃ (L : FluorPhos.LevelScheme) (kq q : ℝ),
        SternVolmer.sternVolmerRatio L.kF kq q ≠ quenchedYieldRatio L kq q) ∧
      (∃ L1 L2 : FluorPhos.LevelScheme,
        L1.s1Total = L2.s1Total ∧
          (∀ (kq q : ℝ), 0 ≤ kq → 0 ≤ q →
            quenchedYieldRatio L1 kq q = quenchedYieldRatio L2 kq q) ∧
          L1.phosphorescenceYield ≠ L2.phosphorescenceYield) ∧
      (∃ L1 L2 : FluorPhos.LevelScheme,
        L1.fluorescenceYield = L2.fluorescenceYield ∧
          SternVolmer.sternVolmerConstant L1.s1Total 1 ≠
            SternVolmer.sternVolmerConstant L2.s1Total 1) := by
  refine ⟨⟨schemeA, 2, 3, naive_k0_eq_kF_fails⟩,
    ⟨schemeA, schemeC, ?_, ?_, ?_⟩, ⟨schemeD, schemeE, ?_, ?_⟩⟩
  · exact phosphorescence_not_determined_by_sv.1
  · exact phosphorescence_not_determined_by_sv.2.1
  · exact phosphorescence_not_determined_by_sv.2.2
  · exact fluorescence_yield_insufficient_for_sv.1
  · exact fluorescence_yield_insufficient_for_sv.2

/-! ## Concrete non-empty witnesses / 具体非空见证 -/

namespace Examples

/-- 见证桥（中文）：方案 A 在 $k_q=2$、$q=3$ 处的规范桥，$k_0=4$。
    Witness bridge: the canonical bridge of scheme A at $k_q=2$, $q=3$, with
    $k_0=4$. -/
noncomputable def bridgeA : QuenchingBridge schemeA :=
  canonicalBridge schemeA 2 3 (by norm_num) (by norm_num)

/-- 方案 A 的 S₁ 总速率（中文）：$K=4$。
    S₁ total rate of scheme A: $K=4$. -/
theorem witness_s1Total : schemeA.s1Total = 4 := by
  norm_num [schemeA, FluorPhos.LevelScheme.s1Total]

/-- 方案 A 的荧光产率（中文）：$\Phi_F=1/4$。
    Fluorescence yield of scheme A: $\Phi_F=1/4$. -/
theorem witness_fluorescenceYield : schemeA.fluorescenceYield = 1 / 4 := by
  rw [FluorPhos.LevelScheme.fluorescenceYield_eq]
  norm_num [schemeA, FluorPhos.LevelScheme.s1Total]

/-- 方案 A 的磷光产率（中文）：$\Phi_P=1/8$。
    Phosphorescence yield of scheme A: $\Phi_P=1/8$. -/
theorem witness_phosphorescenceYield : schemeA.phosphorescenceYield = 1 / 8 := by
  norm_num [schemeA, FluorPhos.LevelScheme.phosphorescenceYield,
    FluorPhos.LevelScheme.intersystemCrossingYield,
    FluorPhos.LevelScheme.tripletPhosphorescenceBranching,
    FluorPhos.branchingRatio, FluorPhos.LevelScheme.s1Total,
    FluorPhos.LevelScheme.t1Total]

/-- 方案 A 在 $k_q=2$、$q=3$ 处的猝灭荧光产率（中文）：$1/10$。
    Quenched fluorescence yield of scheme A at $k_q=2$, $q=3$: $1/10$. -/
theorem witness_quenchedFluorescenceYield :
    quenchedFluorescenceYield schemeA 2 3 = 1 / 10 := by
  norm_num [quenchedFluorescenceYield, quenchedS1Rate, schemeA,
    FluorPhos.LevelScheme.s1Total]

/-- 方案 A 在 $k_q=2$、$q=3$ 处的未猝灭/猝灭荧光产率比（中文）：$5/2$。
    Unquenched/quenched fluorescence-yield ratio of scheme A at $k_q=2$,
    $q=3$: $5/2$. -/
theorem witness_ratio : quenchedYieldRatio schemeA 2 3 = 5 / 2 := by
  norm_num [quenchedYieldRatio, quenchedFluorescenceYield, quenchedS1Rate,
    FluorPhos.LevelScheme.fluorescenceYield, FluorPhos.branchingRatio,
    FluorPhos.LevelScheme.s1Total, schemeA]

/-- 方案 A 的 S₁ 总速率与 $k_q=2$、$q=3$ 处的 Stern–Volmer 比值（中文）：
$I_0/I=5/2$。
    Stern–Volmer ratio of scheme A at $k_q=2$, $q=3$: $I_0/I=5/2$. -/
theorem witness_sternVolmer :
    SternVolmer.sternVolmerRatio schemeA.s1Total 2 3 = 5 / 2 := by
  norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate,
    schemeA, FluorPhos.LevelScheme.s1Total]

/-- 桥下一致性见证（中文）：右端 $I_0/I$ 与左端荧光产率比都等于 $5/2$。
    Bridge-agreement witness: the right $I_0/I$ and the left fluorescence-yield
    ratio both equal $5/2$. -/
theorem witness_agreement :
    SternVolmer.sternVolmerRatio bridgeA.k0 bridgeA.kq bridgeA.q
        = quenchedYieldRatio schemeA 2 3 ∧
      quenchedYieldRatio schemeA 2 3 = 5 / 2 ∧
      SternVolmer.sternVolmerRatio schemeA.s1Total 2 3 = 5 / 2 :=
  ⟨bridge_agreement schemeA bridgeA, witness_ratio, witness_sternVolmer⟩

/-- 零猝灭剂见证（中文）：$q=0$ 时两端的比值都为 $1$，猝灭荧光产率回到
$\Phi_F=1/4$。
    Zero-quencher witness: at $q=0$ both ratios equal $1$ and the quenched
    fluorescence yield returns to $\Phi_F=1/4$. -/
theorem witness_zero :
    quenchedYieldRatio schemeA 2 0 = 1 ∧
      SternVolmer.sternVolmerRatio schemeA.s1Total 2 0 = 1 ∧
      quenchedFluorescenceYield schemeA 2 0 = schemeA.fluorescenceYield := by
  refine ⟨?_, ?_, quenchedFluorescenceYield_zero schemeA 2⟩
  · exact quenchedYieldRatio_zero schemeA 2 (by norm_num)
  · exact SternVolmer.sternVolmer_intercept schemeA.s1Total 2 (s1Total_ne_zero schemeA)

/-- 磷光/荧光产率比不变性见证（中文）：
$\Phi_P(q)/\Phi_F(q)=\Phi_P/\Phi_F$。
    Invariance witness for the phosphorescence/fluorescence yield ratio:
    $\Phi_P(q)/\Phi_F(q)=\Phi_P/\Phi_F$. -/
theorem witness_phosphorescence_ratio :
    quenchedPhosphorescenceRatio schemeA 2 3 =
      schemeA.phosphorescenceYield / schemeA.fluorescenceYield :=
  quenchedPhosphorescenceRatio_eq schemeA 2 3 (by norm_num) (by norm_num)

/-- `Result` 在见证桥上的实例化（中文）：主声明的关键子句在具体参数处成立。
    Instantiation of `Result` on the witness bridge: the key clauses of the
    main declaration hold at concrete parameters. -/
theorem witness_Result :
    SternVolmer.sternVolmerRatio bridgeA.k0 bridgeA.kq bridgeA.q = 5 / 2 ∧
      quenchedYieldRatio schemeA 2 3 = 5 / 2 ∧
      quenchedFluorescenceYield schemeA 2 3 = 1 / 10 ∧
      schemeA.phosphorescenceYield = 1 / 8 := by
  have h := Result schemeA bridgeA
  refine ⟨?_, witness_ratio, witness_quenchedFluorescenceYield,
    witness_phosphorescenceYield⟩
  rw [h.2.2.1]
  exact witness_ratio

end Examples

end ChemRelation
