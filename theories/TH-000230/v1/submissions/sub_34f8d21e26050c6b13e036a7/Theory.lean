import Proofs

/-!
# TIFE — theory document
-/

namespace TIFE

/-- Bundle of the proved claims. -/
structure Bundle where
  endpoint : ∀ EA EB : ℝ, endpointStatement EA EB
  path_derivative : ∀ EA EB : ℝ, pathDerivativeStatement EA EB
  ftc : ∀ EA EB : ℝ, ftcStatement EA EB
  avg : avgEnsembleStatement
  free_energy_derivative : freeEnergyDerivativeStatement
  ti : tiStatement
  sample : sampleStatement

def composed_bundle : Bundle :=
  { endpoint := endpoint
    path_derivative := path_derivative
    ftc := ftc
    avg := fun ι _ P lam => avg_eq_ensembleAverage P lam
    free_energy_derivative := fun ι _ P lam => freeEnergy_hasDerivAt P lam
    ti := fun ι _ P => ti_formula P
    sample := fun ι _ P M q => sample_identity P M q }

def theory_summary : String :=
  "热力学积分：沿线性耦合路径 E(λ)=λE_A+(1−λ)E_B，端点 E(0)=E_B、E(1)=E_A，∂E/∂λ=E_A−E_B " ++
  "（逐点可微）。不含熵时 ∫₀¹∂E/∂λ dλ = E(1)−E(0)。对有限构型上的正则系综族（β>0，复用 kernel " ++
  "`DiscreteEnsemble`），配分函数 Q(λ)=∑_q e^{−βE(λ,q)}>0，Helmholtz 自由能 A(λ)=−(1/β)lnQ(λ) " ++
  "在每个 λ 满足 A'(λ)=⟨∂E/∂λ⟩_λ（系综平均），再对 λ 用微积分基本定理得热力学积分公式 " ++
  "A(1)−A(0)=∫₀¹⟨∂E/∂λ⟩dλ。对任意 M 个构型，有限样本平均的积分恒等式 " ++
  "∫₀¹⟨∂E/∂λ⟩_M dλ=⟨E_A−E_B⟩_M 对任意样本精确成立。 / Thermodynamic integration: along the linear " ++
  "coupling path E(λ)=λE_A+(1−λ)E_B with endpoints E(0)=E_B, E(1)=E_A and ∂E/∂λ=E_A−E_B, the " ++
  "entropy-free identity is ∫₀¹∂E/∂λ dλ = E(1)−E(0). For a finite-configuration canonical ensemble " ++
  "family (β>0, reusing the kernel `DiscreteEnsemble`), the partition function Q(λ)=∑_q e^{−βE(λ,q)}>0 " ++
  "and the Helmholtz free energy A(λ)=−(1/β)lnQ(λ) satisfy A'(λ)=⟨∂E/∂λ⟩_λ at every λ, and the " ++
  "fundamental theorem of calculus gives the thermodynamic integration formula " ++
  "A(1)−A(0)=∫₀¹⟨∂E/∂λ⟩dλ. For any M configurations the finite-sample identity " ++
  "∫₀¹⟨∂E/∂λ⟩_M dλ=⟨E_A−E_B⟩_M holds exactly."

end TIFE
