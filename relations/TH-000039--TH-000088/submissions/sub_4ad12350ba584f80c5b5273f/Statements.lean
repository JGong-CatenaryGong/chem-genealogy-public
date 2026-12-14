/-
  ChemRelation — main relation statements between

  * TH-000039 "Stokes Shift" (`StokesShift`), with the accepted results
    `StokesShift.stokes_shift_eq_two_lambda`, `StokesShift.stokes_shift_independent_of_e00`,
    `StokesShift.stokes_shift_eq_twice_reorganization_energy`,
    `StokesShift.absorptionEnergy_eq` and `StokesShift.emissionEnergy_eq`, and
  * TH-000088 "Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule" (`TRK`), with the accepted
    results `TRK.Card.card_trk_sum_rule`, `TRK.Card.card_double_commutator` and
    `TRK.trkSum_eq`.

  ## What is and is not claimed / 主张与不主张

  The strict relation is a **conditional composition** (`conditionalComposition`), not an
  implication, a model equivalence or a result equivalence.

  The two artifacts share one object: the vertical electronic energy gap. The left theory
  calls it $S_1(q)-S_0(q)$ (`StokesShift.verticalGap`) and evaluates it at the absorption
  ($q=0$) and emission ($q=1$) configurations; the right theory calls it $E_1-E_0$, the
  transition energy out of the ground level of its energy table. The symbol mapping
  `ChemRelation.energyTable` reads the two surfaces as a two-level TRK energy table, so that
  the accepted `TRK.dipoleWeight` is "vertical gap times squared transition dipole"
  (`ChemRelation.dipoleWeight_eq`).

  1. **`ChemRelation.Result`** (the composition). Under the bridge premise BP-2L
     (`ChemRelation.bridgePremise`): the two-surface electronic system saturates the right
     theory's canonical double commutator at the absorption and at the emission
     configuration. Then the accepted sum rule and the accepted double commutator hold at
     both configurations; both transition dipoles are nonzero and the TRK invariant is
     $\Delta E(q)\,|x_{10}(q)|^2=\hbar^2/2m_e$ at $q=0$ and $q=1$; the accepted Stokes shift
     and reorganisation energy are decoded from the two dipoles,
     $\Delta E_{Stokes}=\frac{\hbar^2}{2m_e}\bigl(|x_{10}(0)|^{-2}-|x_{10}(1)|^{-2}\bigr)$;
     and under the card's $\lambda>0$ the two squared dipoles differ (for
     $0<\lambda<e_{00}$ the emission-configuration dipole is the larger one).
  2. **`ChemRelation.Exclusion`** (exclusion point). BP-2L together with a
     configuration-independent squared dipole (BP-CONDON, `ChemRelation.condonDipoleSq`)
     forces $\lambda=0$. For $\lambda>0$ the two premises exclude each other
     (`ChemRelation.compatibility_boundary`). **`ChemRelation.ExcitedLevelBoundary`**: BP-2L
     is a ground-level statement; out of the excited level the two-level total is $-1$.
  3. **`ChemRelation.witness`**: a concrete non-empty witness with explicit numbers
     ($\lambda=3$, $e_{00}=5$, $m_e=1$, $\hbar^2=16$, dipoles $1$ and $2$), and
     **`ChemRelation.witness_degenerate`**: the $\lambda=0$ point built from the right
     artifact's own two-level numbers, where BP-2L and BP-CONDON hold together.
  4. **`ChemRelation.ResultExplicit`**: the unpacking twin of `ChemRelation.Result`, with
     every premise an explicit hypothesis of the right theory's own predicates.

  No claim is made that either theory implies the other, that the two model classes
  coincide, that the two main theorems state the same result, or that BP-2L holds for a
  real molecule (the right card itself warns that a truncated spectral sum need not
  saturate).

  严格关系是**条件组合**（`conditionalComposition`），不是蕴含、模型内等价或结果等价。
  两个工件共享同一个对象——垂直电子能隙：左端称 $S_1(q)-S_0(q)$，右端称 $E_1-E_0$。
  在桥前提 BP-2L 下，`ChemRelation.Result` 证明：右端已接受的求和定则与双对易子在吸收、发射两个
  构型处成立；TRK 不变量为“能隙 × 偶极平方 = $\hbar^2/2m_e$”；已接受的 Stokes 位移与重组能可由
  两个偶极解码；在 $\lambda>0$ 下两个偶极平方不同。`ChemRelation.Exclusion` 给出排除点：
  BP-2L 与 Condon 近似在 $\lambda>0$ 时互斥。不主张两理论相互蕴含、模型类重合、两条主定理表述
  同一结果，也不主张 BP-2L 对真实分子成立。

  ## Layout / 模块布局

  * `Proofs/LeftInterface.lean` — TH-000039 accepted artifact (submission
    `sub_ac7fe162f522d9c79053609c`), namespace `StokesShift`;
  * `Proofs/RightInterface.lean` — TH-000088 accepted artifact (submission
    `sub_292b4459d0e79bd249270a80`), namespace `TRK`;
  * `Definitions.lean` — symbol mapping (`energyTable`, `electronicGap`, `dipoleWeight_eq`),
    bridge premises (`trkSaturated`, `bridgePremise`, `condonDipoleSq`) and the conclusion
    `CompositionConclusion`;
  * `Proofs/Composition.lean` — the definitional layer and the layer under BP-2L, ending in
    the decoding of the Stokes shift;
  * `Proofs/Boundary.lean` — the exclusion point, dipole ordering, the e₀₀ contrast, the zero
    dipole, the excited-level boundary and the compatibility boundary;
  * `Proofs/Witnesses.lean` — the concrete numbers of the witnesses;
  * `Proofs.lean` — aggregate proof module;
  * `Statements.lean` — this file;
  * `Theory.lean` — root module with the axiom audit.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

/-- **Main declaration: the conditional composition.** For every $m_e\neq0$, $\hbar^2\neq0$,
every dipole function $x$ with real hermitian position matrix at the absorption and emission
configurations, and every model satisfying the bridge premise BP-2L
(`ChemRelation.bridgePremise`): `ChemRelation.CompositionConclusion` holds — the accepted TRK
sum rule and double commutator hold for the two-surface electronic system at both
configurations, and the accepted Stokes shift and reorganisation energy are recovered from the
two TRK-saturated transition dipoles.

主声明：在 $m_e\neq0$、$\hbar^2\neq0$、两个构型处位置矩阵实厄米、且桥前提 BP-2L 成立时，
`ChemRelation.CompositionConclusion` 成立：右端已接受的 TRK 求和定则与双对易子在两个构型处成立，
已接受的 Stokes 位移与重组能可由两个 TRK 饱和跃迁偶极解码。 -/
theorem Result {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hsym : hermitianAtBoth x)
    (hbridge : bridgePremise lam e00 me hbarSq x) :
    CompositionConclusion lam e00 me hbarSq x := by
  obtain ⟨hsat0, hsat1⟩ := hbridge
  obtain ⟨hsym0, hsym1⟩ := hsym
  have h0 := saturated_dipole_sq hsat0 hme hh
  have h1 := saturated_dipole_sq hsat1 hme hh
  have hinv0 := saturated_gap_mul_dipole hsat0 hme
  have hinv1 := saturated_gap_mul_dipole hsat1 hme
  have hdec := stokesShift_eq_dipole_decode hsat0 hsat1 hme hh
  have hr := reorganizationEnergy_eq_dipole_decode hsat0 hsat1 hme hh
  refine ⟨⟨saturated_trkSum hsat0 hme hh, saturated_doubleCommutator hsat0 hsym0⟩,
    ⟨saturated_trkSum hsat1 hme hh, saturated_doubleCommutator hsat1 hsym1⟩,
    h0.2.1, h1.2.1, hinv0, hinv1, hdec, hr, ?_, ?_⟩
  · intro hlam heq
    have hz := condon_exclusion hsat0 hsat1 hme hh heq
    linarith [hz]
  · exact dipole_ordering hsat0 hsat1 hme hh

/-- Unpacking twin of `ChemRelation.Result`: every premise is an explicit hypothesis stated
with the right theory's own predicates `TRK.HermitianElements` and
`TRK.CanonicalCommutator` at the two configurations. -/
theorem ResultExplicit {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (hsym0 : TRK.HermitianElements (x 0)) (hsym1 : TRK.HermitianElements (x 1))
    (hcanon0 : TRK.CanonicalCommutator me hbarSq (energyTable lam e00 0) (x 0) 0)
    (hcanon1 : TRK.CanonicalCommutator me hbarSq (energyTable lam e00 1) (x 1) 0) :
    CompositionConclusion lam e00 me hbarSq x :=
  Result hme hh ⟨hsym0, hsym1⟩ ⟨hcanon0, hcanon1⟩

/-- **Exclusion point / distinguishability.** Under BP-2L (with $m_e\neq0$,
$\hbar^2\neq0$): a configuration-independent squared transition dipole forces $\lambda=0$;
under the card's $\lambda>0$ the squared dipoles at the two configurations differ, and so do
the dipoles themselves.
排除点：BP-2L 下，Condon 近似（偶极平方不随构型变化）迫使 $\lambda=0$；在 $\lambda>0$ 下两个
构型处的偶极不同。 -/
theorem Exclusion {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hbridge : bridgePremise lam e00 me hbarSq x) :
    (condonDipoleSq x → lam = 0) ∧
    (0 < lam → ¬ condonDipoleSq x) ∧
    (x 0 1 0 = x 1 1 0 → lam = 0) ∧
    (0 < lam → x 0 1 0 ≠ x 1 1 0) := by
  obtain ⟨hs0, hs1⟩ := hbridge
  refine ⟨fun h => condon_exclusion hs0 hs1 hme hh h,
    fun hlam h => absurd (condon_exclusion hs0 hs1 hme hh h) (by linarith),
    fun h => condon_exclusion_pointwise hs0 hs1 hme hh h,
    fun hlam h => hlam.ne' (condon_exclusion_pointwise hs0 hs1 hme hh h)⟩

/-- **Boundary of BP-2L.** Under BP-2L at a configuration the accepted sum rule holds out of
the ground level only: out of the excited level the two-level total is $-1$ and the accepted
`TRK.CanonicalCommutator` fails. BP-2L is a ground-level statement, and a two-level truncation
cannot saturate the sum rule from both of its levels.
BP-2L 的边界：它只是基态能级上的陈述；在激发能级上二能级表的总振子强度为 $-1$。 -/
theorem ExcitedLevelBoundary {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hx : TRK.HermitianElements (x q))
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    TRK.trkSum me hbarSq (energyTable lam e00 q) (x q) 1 = -1 ∧
      ¬ TRK.CanonicalCommutator me hbarSq (energyTable lam e00 q) (x q) 1 :=
  excited_level_cannot_saturate hsat hx hme hh

/-- **Concrete non-empty witness.** $\lambda=3$, $e_{00}=5$ (so $E_{abs}=8$ and $E_{em}=2$),
$m_e=1$, $\hbar^2=16$ and the dipoles $x_{10}(0)=1$, $x_{10}(1)=2$ of `ChemRelation.xW`:
BP-2L and the basis premise hold, the conclusion of `ChemRelation.Result` holds, the Stokes
shift is $6=\frac{16}{2}\bigl(1-\frac14\bigr)$, both accepted sum rules read one, the squared
dipoles are ordered as in `ChemRelation.dipole_ordering`, and BP-CONDON fails.
具体见证：$\lambda=3$、$e_{00}=5$、$m_e=1$、$\hbar^2=16$、偶极 $x_{10}(0)=1$、$x_{10}(1)=2$；
`ChemRelation.Result` 的前提可满足且 $\lambda>0$，Stokes 位移为 $6$，两个偶极不同。 -/
theorem witness : CompositionConclusion 3 5 1 16 xW ∧
    StokesShift.stokesShift 3 5 = 6 ∧ xW 0 1 0 = 1 ∧ xW 1 1 0 = 2 ∧
    (16 : ℝ) / (2 * 1) * (1 / (1 : ℝ) ^ 2 - 1 / (2 : ℝ) ^ 2) = 6 ∧
    TRK.trkSum 1 16 (energyTable 3 5 0) (xW 0) 0 = 1 ∧
    TRK.trkSum 1 16 (energyTable 3 5 1) (xW 1) 0 = 1 ∧
    (xW 0 1 0) ^ 2 < (xW 1 1 0) ^ 2 ∧ ¬ condonDipoleSq xW := by
  have hres : CompositionConclusion 3 5 1 16 xW :=
    Result (by norm_num) (by norm_num) witness_hermitian witness_bridge
  obtain ⟨h0, h1, -, -, -, -, -, -, -, hlt⟩ := id hres
  refine ⟨hres, ?_, ?_, ?_, ?_, h0.1, h1.1, hlt (by norm_num) (by norm_num), ?_⟩
  · rw [StokesShift.stokes_shift_eq_two_lambda]
    norm_num
  · norm_num [xW]
  · norm_num [xW]
  · norm_num
  · intro hc
    have hlt' := hlt (by norm_num) (by norm_num)
    unfold condonDipoleSq at hc
    linarith [hc, hlt']

/-- The excited-level boundary in the witness: out of level `1` at the absorption
configuration the accepted `TRK.trkSum` is $-1$, not $1$. -/
theorem witness_excited_level : TRK.trkSum 1 16 (energyTable 3 5 0) (xW 0) 1 = -1 ∧
    ¬ TRK.CanonicalCommutator 1 16 (energyTable 3 5 0) (xW 0) 1 :=
  excited_level_cannot_saturate witness_saturated0 witness_hermitian.1 (by norm_num) (by norm_num)

/-- **Degenerate witness.** The $\lambda=0$ point built from the right artifact's own two-level
numbers ($E=(0,1)$, $x_{01}=2$, $m_e=1$, $\hbar^2=8$): BP-2L, the basis premise and
BP-CONDON all hold together and the Stokes shift vanishes. The exclusion point
`ChemRelation.Exclusion` is sharp.
退化见证：$\lambda=0$、$e_{00}=1$，取右端工件自己的二能级数值；BP-2L 与 BP-CONDON 同时成立而
Stokes 位移为零，说明排除点是紧的。 -/
theorem witness_degenerate : bridgePremise 0 1 1 8 xC ∧ hermitianAtBoth xC ∧
    condonDipoleSq xC ∧ StokesShift.stokesShift 0 1 = 0 ∧
    TRK.trkSum 1 8 (energyTable 0 1 0) (xC 0) 0 = 1 ∧
    TRK.trkSum 1 8 (energyTable 0 1 1) (xC 1) 0 = 1 := by
  refine ⟨witness_degenerate_bridge, witness_degenerate_hermitian, witness_degenerate_condon, ?_,
    saturated_trkSum witness_degenerate_saturated0 (by norm_num) (by norm_num),
    saturated_trkSum witness_degenerate_saturated1 (by norm_num) (by norm_num)⟩
  rw [StokesShift.stokes_shift_eq_two_lambda]
  norm_num

end ChemRelation
