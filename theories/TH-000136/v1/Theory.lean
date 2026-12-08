/-
  Rouse Normal Modes and Relaxation Spectrum — root module.
  Rouse 简正模与松弛谱 — 根模块。

  Theory Card: TH-000136 (v1), topic t33 (Polymer Physics).
  理论卡：TH-000136（v1），主题 t33（高分子物理）。

  What is formalized / 形式化内容:
  * the free-end, free-draining Rouse chain diagonalizes into cosine modes
    `c_p(j) = cos(pπ(j+1/2)/N)` that are eigenvectors of the discrete Neumann
    Rouse operator with eigenvalues `λ_p = 4 sin²(pπ/2N)`, with norm² `N/2`
    and mutual orthogonality (`Rouse.rouse_normal_mode_spectrum`);
  * the exact Gaussian-chain amplitude
    `⟨|X_p|²⟩ = b²/(4 sin²(pπ/2N))` for `1 ≤ p ≤ N-1`
    (`Rouse.rouse_mode_amplitude`);
  * the spectral rate `1/τ_p = k λ_p/ζ` and the card's explicit
    `τ_p = ζ b²/(12 k_B T sin²(pπ/2N))`
    (`Rouse.rouse_mode_rate`, `Rouse.rouse_mode_tau`);
  * the exponential ensemble autocorrelation
    `⟨X_p(t) X_p(0)⟩ = [b²/(4 sin²(pπ/2N))] e^{-t/τ_p}`
    (`Rouse.rouse_mode_autocorrelation`);
  * `τ_1` is the slowest internal time and
    `τ_1/N² → ζ b²/(3 π² k_B T)` as `N → ∞`
    (`Rouse.rouse_slowest_internal_time`, `Rouse.rouse_tau_one_asymptotic`);
  * the `p = 0` mode is `sqrt(2N)` times the center of mass
    (`Rouse.rouse_zero_mode_centerOfMass`).

  已形式化：自由端自由排水 Rouse 链的余弦简正模对角化与本征值、精确高斯链
  振幅、谱松弛速率与显式 `τ_p` 公式、指数系综自相关、最慢内模 `τ_1` 及其
  二次链长渐近，以及 `p = 0` 质心模。

  What is NOT claimed / 未声称:
  * no hydrodynamic interactions, entanglement, hydrodynamic screening or
    non-harmonic local constraints (card non-claim);
  * no derivation of the Gaussian-chain covariance from a microscopic
    Hamiltonian: it is an explicit model hypothesis (`gaussianCovariance`);
  * the ensemble second moment is identified with the Gaussian-chain amplitude
    by an explicit hypothesis `hvar` in the autocorrelation theorem;
  * no comparison with experiment or simulation.

  未声称：流体力学相互作用、缠结、流体力学屏蔽或非谐和局域约束；不从微观
  哈密顿量推导高斯链协方差（它是显式模型假设）；自相关定理中系综二阶矩与
  高斯链振幅的等同是显式假设 `hvar`；不与实验或模拟比较。

  Toolchain / 工具链: leanprover/lean4:v4.36.0 (mathlib v4.36.0),
  kernel release `kernel-1.0.0` (`lean-4.36.0-mathlib-v4.36.0`).
  No full `import Mathlib`; all proofs are complete and use only the three
  standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Statements
