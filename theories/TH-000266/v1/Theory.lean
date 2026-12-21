import Definitions
import Statements
import Proofs

/-!
# Isothermal–Isobaric Enthalpy Response and Fluctuations (TH-000266)

This artifact formalizes the classical isothermal–isobaric (`NPT`) ensemble
fluctuation–response identities from Theory Card TH-000266.

For a classical `N`-particle system with canonical partition function
`Z_N(V, β) = ∫_{Γ_N(V)} exp(-β * E_N(Γ)) dΓ` (dimensionless, with `V` in `m³`,
normalized phase-space measure `dΓ`, and internal energy `E_N` in `J`), the NPT
partition function at fixed `N` and pressure `p` (in `Pa`) is
`Δ_N(β, p) = V₀⁻¹ * ∫₀^∞ Z_N(V, β) * exp(-β * p * V) dV`, where `V₀ > 0` is a
fixed reference volume independent of `β` and `p`. With microscopic enthalpy
`𝓗(Γ, V) = E_N(Γ) + p * V` (in `J`), `β = 1/(kB*T)` (in `J⁻¹`), `kB` in
`J·K⁻¹`, and `T` in `K`:

* `NPT.npt_fluctuation_response` (primary theorem) proves, under convergence of
  the required integrals, finite first and second moments, and differentiability
  under the integral sign with `N, p` held fixed:
  1. `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`;
  2. `Var(𝓗) = ∂²β ln Δ_N |ₚ ≥ 0` (non-negativity proved via the centered
     second moment `∫ (𝓗 - ⟨𝓗⟩)² w ≥ 0`);
  3. `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)` in `J·K⁻¹`;
  4. changing `V₀` to `c * V₀` (`c > 0`) multiplies `Δ_N` by `c⁻¹` and leaves
     `⟨𝓗⟩`, `Var(𝓗)`, and `C_p` unchanged.
* `NPT.npt_fluctuation_response_of_dominated` discharges differentiation under
  both the `dΓ` and `dV` integral signs from explicit local domination bounds
  (`NPT.FiberedNPT.DominatedRegularity`).
* `NPT.idealGas1D_npt_response` instantiates the framework with a concrete
  one-dimensional classical ideal gas (`Z_1(V, β) = (V/h)√(2πm/β)`,
  `Δ_1(β, p) = √(2πm)/(h V₀ p²) β^(-5/2)`), proving
  `⟨𝓗⟩ = (5/2) kB T`, `Var(𝓗) = (5/2) (kB T)² > 0`, and `C_p = (5/2) kB > 0`.

No assertion is made about any particular molecular-dynamics barostat or about
nonanalytic thermodynamic-limit phase transitions.

本工件形式化理论卡 TH-000266 的经典等温等压（NPT）系综涨落–响应恒等式。
在积分收敛、一阶与二阶矩有限且可在固定 `N,p` 下于积分号下求导的假设下，主定理
`NPT.npt_fluctuation_response` 证明：`⟨𝓗⟩ = -∂β ln Δ_N`、`Var(𝓗) = ∂²β ln Δ_N ≥ 0`
（通过中心化二阶矩积分非负性证明）、`C_p = Var(𝓗)/(kB*T²)`，以及改变固定参考体积 `V₀`
仅将 `Δ_N` 乘以常数而保持上述响应量不变。`NPT.npt_fluctuation_response_of_dominated`
进一步由显式局部控制条件推出积分号下求导；`NPT.idealGas1D_npt_response` 以一维经典理想气体
给出严格正焓方差与热容的精确非空见证。本工件不对任何特定分子动力学恒压算法或热力学极限
相变的非解析性作断言。
-/
