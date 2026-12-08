/-
  PIB — root module for TH-000157, the particle in an infinite square well.

  Model / 模型:
  A single particle of mass `m` confined to `0 ≤ x ≤ L`, with `V = 0` inside
  and `V = ∞` outside.  The card's closed-form levels and eigenfunctions are
  represented by `PIB.wellEnergy` and `PIB.wellWavefunction`; the
  three-dimensional box energy is `PIB.boxEnergy`.  All positivity hypotheses
  on `h`, `m`, `L`, `a`, `b`, `c` are explicit theorem arguments.

  单粒子限制在 `0 ≤ x ≤ L`，阱内 `V = 0`、阱外 `V = ∞`。卡片闭式能级与
  本征函数由 `PIB.wellEnergy`、`PIB.wellWavefunction` 表示；三维箱能量为
  `PIB.boxEnergy`。`h`、`m`、`L`、`a`、`b`、`c` 的正性都是定理的显式参数。

  Established / 已建立:
  * `PIB.spectrum_and_nodes`: for `h, m, L > 0` and `n ≥ 1`,
    `E_n > 0`, positive levels are nondegenerate, `ψ_n(0) = ψ_n(L) = 0`,
    the interior zeros of `ψ_n` are exactly `{k L / n | 1 ≤ k < n}`,
    there are `n - 1` such nodes, and `∫₀^L |ψ_n|² dx = 1`.
  * `PIB.ground_state`: `E_1 = h²/(8mL²) > 0` and `E_1 ≤ E_n` for `n ≥ 1`.
  * `PIB.schrodinger_eigenvalue`: inside the well,
    `-(ħ²/2m) ψ_n'' = E_n ψ_n` with `ħ = h/(2π)`.
  * `PIB.zero_mode_excluded`: the `n = 0` mode is identically zero, has
    energy zero and zero norm, so it is not a normalized state.
  * `PIB.three_dimensional_box`: the box energy is positive for all positive
    triples, and `(1,1,2)` and `(1,2,1)` are degenerate in a cube.

  已建立：`PIB.spectrum_and_nodes` 给出正能级、无简并、边界条件、内部节点
  精确刻画与计数、归一化；`PIB.ground_state` 给出基态公式、正性与最小性；
  `PIB.schrodinger_eigenvalue` 给出阱内本征方程；`PIB.zero_mode_excluded`
  说明 `n = 0` 为零函数、零范数；`PIB.three_dimensional_box` 给出三维箱
  正性与立方箱简并。

  Not claimed / 未声称:
  * no proof that the listed levels exhaust the spectrum of a self-adjoint
    Hamiltonian (completeness / spectral theorem is not formalized);
  * no time-dependent dynamics, no scattering, no perturbation theory;
  * no numerical values of `h` and `m` and no unit conversion beyond the
    coherent-SI reading of the parameters.

  未声称：不证明所列能级穷尽自伴哈密顿量的谱（未形式化完备性/谱定理）；
  不含含时动力学、散射或微扰论；不固定 `h`、`m` 的数值，也不做相干 SI
  之外的单位换算。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

namespace PIB

end PIB

/-! Axiom audit of the primary declaration and its supporting theorems.
The expected output contains only `propext`, `Classical.choice` and
`Quot.sound` (or no axioms). -/
#print axioms PIB.spectrum_and_nodes
#print axioms PIB.ground_state
#print axioms PIB.schrodinger_eigenvalue
#print axioms PIB.zero_mode_excluded
#print axioms PIB.three_dimensional_box
#print axioms PIB.wavefunction_normalized
#print axioms PIB.wavefunction_eq_zero_iff_node
#print axioms PIB.interiorNodeSet_card
#print axioms PIB.cube_degeneracy
#print axioms PIB.spectralModel_energy
