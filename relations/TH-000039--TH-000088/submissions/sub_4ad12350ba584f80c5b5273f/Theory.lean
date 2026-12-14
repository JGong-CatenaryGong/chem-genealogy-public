/-
  ChemRelation — root module for the relation between
  TH-000039 Stokes Shift (`StokesShift`) and
  TH-000088 Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule (`TRK`).

  ## Verdict / 结论

  本关系是 **条件组合**（`conditionalComposition`），不是无条件的蕴含、模型内等价或
  结果等价。

  * 左端卡片：基态曲面 $S_0(q)=\lambda q^2$、激发态曲面 $S_1(q)=\lambda(q-1)^2+e_{00}$，吸收能
    $S_1(0)-S_0(0)$、发射能 $S_1(1)-S_0(1)$，二者之差为 Stokes 位移 $2\lambda$，与 $e_{00}$ 无关。
    已接受的结果是 `StokesShift.stokes_shift_eq_two_lambda`、
    `StokesShift.stokes_shift_independent_of_e00` 与
    `StokesShift.stokes_shift_eq_twice_reorganization_energy`。
  * 右端卡片：对 $\hat H=\hat p^2/2m_e+V(\hat x)$ 及其完备正交归一本征基，
    $f_{mn}=2m_e\omega_{mn}|\langle m|\hat x|n\rangle|^2/\hbar$，对全部末态求和为 $1$，来自
    $\langle n|[\hat x,[\hat H,\hat x]]|n\rangle=\hbar^2/m_e$。已接受的结果是
    `TRK.Card.card_trk_sum_rule` 与 `TRK.Card.card_double_commutator`。
  * 两个工件共享同一个对象——垂直电子能隙：左端是 `StokesShift.verticalGap`，右端是能级表中
    的跃迁能 $E_1-E_0$。符号映射 `ChemRelation.energyTable` 把两条曲面读作 TRK 的二能级能级表，
    于是已接受的 `TRK.dipoleWeight` 等于“垂直能隙 × 跃迁偶极平方”。
  * 显式桥前提 BP-2L（`ChemRelation.bridgePremise`）在 Lean 中是显式假设：双曲面电子系统在吸收
    构型 $q=0$ 与发射构型 $q=1$ 处使正则双对易子饱和。

  ## 化学/物理内容 / Chemical and physical content

  在 BP-2L 下，`ChemRelation.Result` 证明：右端已接受的求和定则与双对易子在两个构型处成立；
  TRK 不变量为“垂直能隙 × 偶极平方 = $\hbar^2/2m_e$”；已接受的 Stokes 位移与重组能可由两个
  TRK 饱和跃迁偶极解码：$\Delta E_{Stokes}=\frac{\hbar^2}{2m_e}\bigl(|x_{10}(0)|^{-2}-|x_{10}(1)|^{-2}\bigr)$。
  排除点 `ChemRelation.Exclusion`：若跃迁偶极平方不随构型变化（Condon 近似），则 BP-2L 迫使
  $\lambda=0$；在卡片的 $\lambda>0$ 下二者互斥（`ChemRelation.compatibility_boundary`）。
  该组合不声称两种理论描述同一对象，也不声称两端的结论可以互换：左端是纯经典的二曲面代数，
  没有希尔伯特空间、质量或 $\hbar$；右端没有曲面、重组能或 Stokes 位移。BP-2L 是一种理想化：
  右端卡片自己就提醒截断的谱求和未必饱和。

  Under BP-2L, `ChemRelation.Result` proves that the accepted TRK sum rule and double commutator
  hold for the two-surface electronic system at both configurations, that the TRK invariant is
  "vertical gap times squared dipole $=\hbar^2/2m_e$", and that the accepted Stokes shift and
  reorganisation energy are recovered from the two TRK-saturated transition dipoles. The
  exclusion point `ChemRelation.Exclusion` shows that a configuration-independent squared
  dipole (Condon approximation) forces $\lambda=0$ under BP-2L. The composition does not claim
  that the two theories describe the same object or that their conclusions are interchangeable.

  ## Witness / 见证

  `ChemRelation.witness`：$\lambda=3$、$e_{00}=5$、$m_e=1$、$\hbar^2=16$，偶极 $x_{10}(0)=1$、
  $x_{10}(1)=2$，Stokes 位移 $6=\frac{16}{2}(1-\frac14)$。
  `ChemRelation.witness_degenerate`：$\lambda=0$ 的退化点，取右端工件自己的二能级数值。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements

-- Axiom audit: every declaration must depend only on `propext`,
-- `Classical.choice` and `Quot.sound`.
#print axioms ChemRelation.energyTable
#print axioms ChemRelation.electronicGap
#print axioms ChemRelation.energyTable_zero
#print axioms ChemRelation.energyTable_one
#print axioms ChemRelation.energyTable_sub
#print axioms ChemRelation.absorptionEnergy_eq_gap
#print axioms ChemRelation.emissionEnergy_eq_gap
#print axioms ChemRelation.stokesShift_eq_gap
#print axioms ChemRelation.dipoleWeight_eq
#print axioms ChemRelation.trkSaturated
#print axioms ChemRelation.bridgePremise
#print axioms ChemRelation.hermitianAtBoth
#print axioms ChemRelation.condonDipoleSq
#print axioms ChemRelation.TrkHoldsAt
#print axioms ChemRelation.CompositionConclusion
#print axioms ChemRelation.oscillatorStrength_of_gap
#print axioms ChemRelation.trkSum_two_level
#print axioms ChemRelation.condon_trkSum_difference
#print axioms ChemRelation.condon_trkSum_difference'
#print axioms ChemRelation.saturated_invariant
#print axioms ChemRelation.saturated_dipole_sq
#print axioms ChemRelation.trkSaturated_iff
#print axioms ChemRelation.saturated_gap_mul_dipole
#print axioms ChemRelation.saturated_trkSum
#print axioms ChemRelation.saturated_doubleCommutator
#print axioms ChemRelation.saturated_inv_dipole_sq
#print axioms ChemRelation.stokesShift_eq_dipole_decode
#print axioms ChemRelation.reorganizationEnergy_eq_dipole_decode
#print axioms ChemRelation.saturated_invariant_both
#print axioms ChemRelation.condon_exclusion
#print axioms ChemRelation.condon_exclusion_pointwise
#print axioms ChemRelation.condon_distinguished
#print axioms ChemRelation.dipole_ordering
#print axioms ChemRelation.offset_invariant_shift_rescaled_dipole
#print axioms ChemRelation.offset_dipoles_differ
#print axioms ChemRelation.zero_dipole_cannot_saturate
#print axioms ChemRelation.trkSum_excited_level
#print axioms ChemRelation.excited_level_cannot_saturate
#print axioms ChemRelation.compatibility_boundary
#print axioms ChemRelation.compatibility_boundary_pointwise
#print axioms ChemRelation.xW
#print axioms ChemRelation.xC
#print axioms ChemRelation.xW_hermitian
#print axioms ChemRelation.xC_hermitian
#print axioms ChemRelation.witness_saturated0
#print axioms ChemRelation.witness_saturated1
#print axioms ChemRelation.witness_bridge
#print axioms ChemRelation.witness_hermitian
#print axioms ChemRelation.witness_degenerate_saturated0
#print axioms ChemRelation.witness_degenerate_saturated1
#print axioms ChemRelation.witness_degenerate_bridge
#print axioms ChemRelation.witness_degenerate_hermitian
#print axioms ChemRelation.witness_degenerate_condon
#print axioms ChemRelation.Result
#print axioms ChemRelation.ResultExplicit
#print axioms ChemRelation.Exclusion
#print axioms ChemRelation.ExcitedLevelBoundary
#print axioms ChemRelation.witness
#print axioms ChemRelation.witness_excited_level
#print axioms ChemRelation.witness_degenerate
-- Accepted endpoint declarations: the left results and the right results relied on.
#print axioms StokesShift.stokes_shift_eq_two_lambda
#print axioms StokesShift.stokes_shift_independent_of_e00
#print axioms StokesShift.stokes_shift_eq_twice_reorganization_energy
#print axioms StokesShift.absorptionEnergy_eq
#print axioms StokesShift.emissionEnergy_eq
#print axioms TRK.trkSum_eq
#print axioms TRK.Card.card_trk_sum_rule
#print axioms TRK.Card.card_double_commutator
