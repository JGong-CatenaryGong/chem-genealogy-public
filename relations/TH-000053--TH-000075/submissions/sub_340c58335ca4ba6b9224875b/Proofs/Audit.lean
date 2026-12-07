/-
  ChemRelation — Audit
  公理审计：确认关系工件的主声明、边界引理与具体见证只依赖三个标准公理。

  【中文】本文件只做 `#print axioms` 审计，不引入任何新声明。

  [English] This file only performs the `#print axioms` audit and introduces no new declaration.
-/
import Statements

#print axioms ChemRelation.Result
#print axioms ChemRelation.flatMode_boundary_of_hfOptimal
#print axioms ChemRelation.fockStationarity_insufficient
#print axioms ChemRelation.exampleModel_pairedSurface_isLocalMinimum
#print axioms ChemRelation.scf_solution_isLocalMinimum
#print axioms ChemRelation.not_isLocalMaximum_of_hfOptimal
#print axioms ChemRelation.isLocalMinimum_of_hfOptimal
#print axioms ChemRelation.not_hasTransitionStateSpectrum_of_hfOptimal
#print axioms ChemRelation.negativeModeCount_eq_zero_of_hfOptimal
#print axioms ChemRelation.level_le_potential_of_hfOptimal
#print axioms ChemRelation.maxWitnessModel_isFockSolution
#print axioms ChemRelation.maxWitnessModel_not_isHFOptimal
