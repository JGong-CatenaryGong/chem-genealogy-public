/-
  ChemRelation — root module for the relation between
  TH-000054 LCAO Molecular-Orbital Theory and Bond Order (`LCAO`) and
  TH-000062 Mulliken Population Analysis (`Mulliken`).

  ## Verdict / 结论

  本关系是 **条件组合**（`conditionalComposition`），不是无条件的蕴含、模型内等价或
  结果等价。

  * 左端卡片：分子轨道按原子轨道展开，系数由久期方程确定，电子按 Pauli 原理填充，
    双原子键级为 $BO=(n_b-n_a)/2$，$BO>0$ 预言净成键。已接受的结果是
    `LCAO.stationary_iff_secular`、`LCAO.pauli` 与 `LCAO.positive_iff`。
  * 右端卡片：“对实 LCAO 系数、轨道占据数 $n_i$ 与重叠 $S_{\mu\nu}$”定义基函数总布居
    $N_\mu$、原子总布居 $N_A=\sum_{\mu\in A}(PS)_{\mu\mu}$ 与净电荷 $Q_A=Z_A-N_A$，
    轨道归一化给出 $\sum_\mu N_\mu=\sum_A N_A=N$ 与 $\sum_AQ_A=\sum_AZ_A-N$。已接受的结果是
    `Mulliken.PopulationModel.mullikenConservation`。
  * 右端的输入正是左端的对象。显式桥前提 `ChemRelation.bridgePremise`（重叠矩阵对称且对角为 1、
    每个分子轨道按重叠度规归一化）在 Lean 中是显式假设，符号映射 `ChemRelation.toMulliken`
    把久期方程的解、Pauli 填充表与重叠矩阵读成一个 Mulliken 布居模型。

  ## 化学/物理内容 / Chemical and physical content

  Mulliken 布居分析是对 LCAO 分子轨道系数的后处理，因此可以严格组合的部分是：一个满足桥前提的
  LCAO 模型携带一个 Mulliken 模型，右端的四条守恒恒等式对它成立，而且守恒的电子数正是左端填充表的
  总电子数 $N=n_b+n_a+n_{nb}$。于是键级 $BO=n_b+\tfrac12n_{nb}-\tfrac12N$，成键判据 $BO>0$
  等价于 $N<2n_b+n_{nb}$，即只涉及 Mulliken 守恒总量的命题。在对称（同核）双原子机制中，
  左端的久期方程加上两条机制前提迫使“成键”轨道为对称解、“反键”轨道为反对称解，此时键级恰等于
  Mulliken 收缩的非对角元 $(PS)_{01}=\tfrac12(n_b-n_a)$，而每个原子的总布居都是 $N/2$，不携带键级信息。
  该组合不声称两种理论描述同一对象，也不声称两端的判据可以互换：久期方程是齐次的，给不出归一化；
  Mulliken 模型不依赖成键/反键标签，键级相反的两个模型共享同一个 Mulliken 模型。

  Mulliken population analysis is a post-processing step for LCAO coefficients, so what composes
  rigorously is: an LCAO model satisfying the bridge premises carries a Mulliken model, the four
  accepted conservation identities hold for it, and the conserved electron number is the total of
  the LCAO filling table. Hence $BO=n_b+\tfrac12n_{nb}-\tfrac12N$ and $BO>0\iff N<2n_b+n_{nb}$,
  a statement about Mulliken's conserved totals only. Under the two regime premises BP-ORDER
  and BP-LOWER, the secular equation of the symmetric two-AO diatomic forces the
  labelled-bonding orbital to be the symmetric solution, and the bond order is exactly the
  off-diagonal Mulliken contraction $(PS)_{01}=\tfrac12(n_b-n_a)$, while the gross population
  of each atom is $N/2$ and carries no bond-order information. The composition does not
  claim that the two theories describe the same object or that their criteria are interchangeable.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements

-- Axiom audit: every declaration must depend only on `propext`,
-- `Classical.choice` and `Quot.sound`.
#print axioms ChemRelation.occOf
#print axioms ChemRelation.occupations
#print axioms ChemRelation.bondingElectrons
#print axioms ChemRelation.antibondingElectrons
#print axioms ChemRelation.nonbondingElectrons
#print axioms ChemRelation.bondOrderOf
#print axioms ChemRelation.bridgePremise
#print axioms ChemRelation.toMulliken
#print axioms ChemRelation.symH
#print axioms ChemRelation.symS
#print axioms ChemRelation.psOffDiagonalOf
#print axioms ChemRelation.overlapPopulationOf
#print axioms ChemRelation.diatomicLabels
#print axioms ChemRelation.swapKind
#print axioms ChemRelation.swapLabels
#print axioms ChemRelation.toLCAO
#print axioms ChemRelation.symH_symm
#print axioms ChemRelation.symS_symm
#print axioms ChemRelation.symS_diag
#print axioms ChemRelation.bothSlots
#print axioms ChemRelation.noSlots
#print axioms ChemRelation.h2Coeff
#print axioms ChemRelation.h2Energy
#print axioms ChemRelation.h2Slots
#print axioms ChemRelation.h2SecularB
#print axioms ChemRelation.h2SecularA
#print axioms ChemRelation.h2Normalized
#print axioms ChemRelation.h2Model
#print axioms ChemRelation.he2Model
#print axioms ChemRelation.asymH
#print axioms ChemRelation.asymS
#print axioms ChemRelation.asymCoeff
#print axioms ChemRelation.asymEnergy
#print axioms ChemRelation.asymSecular
#print axioms ChemRelation.asymNormalized
#print axioms ChemRelation.asymS_symm
#print axioms ChemRelation.asymModel
#print axioms ChemRelation.fin2_one_ne_zero
#print axioms ChemRelation.fin2_zero_ne_one
#print axioms ChemRelation.kind_partition_nat
#print axioms ChemRelation.kind_partition
#print axioms ChemRelation.stationary_of_secular
#print axioms ChemRelation.toMulliken_conservation
#print axioms ChemRelation.toMulliken_electronNumber
#print axioms ChemRelation.toMulliken_totals
#print axioms ChemRelation.toMulliken_pauli
#print axioms ChemRelation.bondOrder_eq_total
#print axioms ChemRelation.positive_iff_total
#print axioms ChemRelation.secular_symmetric
#print axioms ChemRelation.secular_pattern
#print axioms ChemRelation.norm_symmetric_pos
#print axioms ChemRelation.norm_antisymmetric_pos
#print axioms ChemRelation.norm_symmetric
#print axioms ChemRelation.norm_antisymmetric
#print axioms ChemRelation.secular_classification
#print axioms ChemRelation.pattern_of_bonding_lower
#print axioms ChemRelation.electrons_diatomicLabels
#print axioms ChemRelation.coeff_eq_symmetric_antisymmetric
#print axioms ChemRelation.occ_eq_pair
#print axioms ChemRelation.psOffDiagonal_symmetric_antisymmetric
#print axioms ChemRelation.grossPopulation_symmetric_antisymmetric
#print axioms ChemRelation.overlapPopulation_symmetric_antisymmetric
#print axioms ChemRelation.diatomic_pattern
#print axioms ChemRelation.diatomic_norm
#print axioms ChemRelation.diatomic_bondOrder
#print axioms ChemRelation.diatomic_gross
#print axioms ChemRelation.diatomic_atoms
#print axioms ChemRelation.diatomic_overlapPopulation
#print axioms ChemRelation.secular_smul
#print axioms ChemRelation.stationary_smul
#print axioms ChemRelation.unnormalized_secular
#print axioms ChemRelation.unnormalized_total
#print axioms ChemRelation.electrons_swapKind
#print axioms ChemRelation.toMulliken_swapLabels
#print axioms ChemRelation.bondOrder_swapLabels
#print axioms ChemRelation.electronNumber_eq_charge
#print axioms ChemRelation.atomPopulationOf_id
#print axioms ChemRelation.gross_asym
#print axioms ChemRelation.h2_bondOrder
#print axioms ChemRelation.h2_bondOrder'
#print axioms ChemRelation.h2_electronNumber
#print axioms ChemRelation.h2_atomPopulation
#print axioms ChemRelation.h2_netCharge
#print axioms ChemRelation.h2_psOffDiagonal
#print axioms ChemRelation.h2_overlapPopulation
#print axioms ChemRelation.swapped_h2_bondOrder
#print axioms ChemRelation.swapped_h2_toMulliken
#print axioms ChemRelation.he2_bondOrder
#print axioms ChemRelation.he2_bondOrder'
#print axioms ChemRelation.he2_electronNumber
#print axioms ChemRelation.he2_atomPopulation
#print axioms ChemRelation.he2_netCharge
#print axioms ChemRelation.he2_overlapPopulation
#print axioms ChemRelation.asym_bondOrder
#print axioms ChemRelation.asym_atomPopulation
#print axioms ChemRelation.asym_netCharge
#print axioms ChemRelation.CompositionConclusion
#print axioms ChemRelation.Result
#print axioms ChemRelation.ResultExplicit
#print axioms ChemRelation.result_conclusion
#print axioms ChemRelation.DiatomicConclusion
#print axioms ChemRelation.DiatomicResult
#print axioms ChemRelation.diatomic_conclusion
#print axioms ChemRelation.compatibility_boundary
#print axioms ChemRelation.Examples
-- Accepted endpoint declarations: the three left theorems, the right theorems relied on
-- (`mullikenConservation`, `psDiagonalOf_eq_grossPopulationBasisOf`, `sum_netCharge_eq`),
-- and three further accepted results of the right side.
#print axioms LCAO.stationary_iff_secular
#print axioms LCAO.pauli
#print axioms LCAO.positive_iff
#print axioms Mulliken.PopulationModel.mullikenConservation
#print axioms Mulliken.psDiagonalOf_eq_grossPopulationBasisOf
#print axioms Mulliken.PopulationModel.psDiagonal_eq_grossPopulationBasis
#print axioms Mulliken.PopulationModel.sum_netCharge_eq
#print axioms Mulliken.mullikenConservationExplicit
#print axioms Mulliken.mullikenPopulationConservation
