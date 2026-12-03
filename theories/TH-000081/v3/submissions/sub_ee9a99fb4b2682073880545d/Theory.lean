/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 根模块 / Root module.

  中文（卡片陈述）：设共轭原子分为 A、B 两组，且每条最近邻键都连接 A 与 B。
  在统一 Hückel 模型中，若系数 $c_r$ 满足 $E=\alpha+\lambda\beta$ 的轨道方程，
  则取 $r\in A$ 时 $c'_r=c_r$、$r\in B$ 时 $c'_r=-c_r$，所得系数满足
  $E'=\alpha-\lambda\beta$ 的方程。因此非零 $\lambda$ 能级成对出现为
  $(\alpha+\lambda\beta,\alpha-\lambda\beta)$，$\lambda=0$ 能级与自身配对。
  该定理要求连接图为二部图、位点与键参数统一且重叠为零；含同组内部成键的
  奇元环不适用。

  English (Theory Card): Let the conjugated atoms be partitioned into sets A and B
  such that every nearest-neighbor bond joins A to B. In the uniform Hückel model,
  if coefficients $c_r$ satisfy the orbital equation with $E=\alpha+\lambda\beta$,
  then coefficients $c'_r=c_r$ for $r\in A$ and $c'_r=-c_r$ for $r\in B$ satisfy
  the equation with $E'=\alpha-\lambda\beta$. Hence nonzero $\lambda$ levels occur
  in pairs $(\alpha+\lambda\beta,\alpha-\lambda\beta)$, and any $\lambda=0$ level
  is self-paired. The theorem requires a bipartite connectivity graph, uniform
  site and bond parameters, and zero overlap; odd-membered rings with a bond
  within one subset are excluded.

  Module layout / 模块布局:
  * `Definitions` — the alternant framework `ALTPT.AlternantFramework` (Boolean
    side assignment, undirected bond relation, and the hypothesis that every bond
    joins the two sides), the bipartition sign function `ALTPT.signOn` and sign
    matrix `ALTPT.signMatrix`, the bond-sign predicate `ALTPT.IsBondSign`, the
    uniform Hückel matrix `ALTPT.huckelMatrix` (with bare version
    `ALTPT.huckelMatrixOf`), the bond adjacency matrix `ALTPT.bondAdjacency`,
    the zero-overlap secular determinant `ALTPT.secDet`, the π-energy predicate
    `ALTPT.IsPiEnergy`, the orbital equation and its solution space
    (`ALTPT.orbitalEquation`, `ALTPT.orbitalSpace`,
    `ALTPT.HasNontrivialOrbital`), the kernel energy convention
    `ALTPT.huckelConvention`, and the concrete allyl and cyclopropenyl models.
  * `Proofs.Basic` — the algebraic core: `signOn` is a bond sign, diagonal
    conjugation $D\,H(\alpha,\beta)\,D=H(\alpha,-\beta)$, the coefficient
    pairing `ALTPT.orbital_pairing` and its equivalence form
    `ALTPT.orbital_pairing_iff`, the nontrivial-orbital pairing
    `ALTPT.exists_nontrivial_orbital_pairing`, the secular-determinant
    reflection `ALTPT.secDet_reflection`, the level pairing
    `ALTPT.piEnergy_pairing`, the distinctness of nonzero paired levels, the
    symmetric-matrix and $H=\alpha\mathbf{1}+\beta A$ structural facts, and the
    determinant ↔ nontrivial-vector bridge
    `ALTPT.isSecularRoot_iff_exists_nontrivial`.
  * `Proofs.Examples` — concrete instances: the allyl chain with determinant
    $(\alpha-E)((\alpha-E)^2-2\beta^2)$, spectrum
    $\alpha\pm\sqrt2\beta,\alpha$, the explicit coefficient witness
    $(1,\sqrt2,1)$ and its paired partner $(1,-\sqrt2,1)$, a kernel
    `ChemLean.Kernel.SpectralModel` instance for the standard $\beta<0$ allyl
    ladder, and the non-bipartite cyclopropenyl ring with its failing pairing.
  * `Proofs` — proof hub re-exporting both proof modules.
  * `Statements` — the card-level statements: the primary declaration
    `ALTPT.alternant_orbital_pairing` (coefficient sign rule), the iff form,
    the π-energy pairing, the determinant reflection, the λ-dichotomy, the
    self-paired $\lambda=0$ level, the uniform-model identity, the sign
    conjugation, and the scope checks for odd rings.

  Summary of the formalized theory / 形式化内容摘要:
  * The theorem is stated for an arbitrary finite atom type `V` with a Boolean
    bipartition and an undirected bond relation whose bonds all cross the cut.
    The Hückel matrix is $H_{ii}=\alpha$, $H_{ij}=\beta$ on bonds and $0$
    otherwise; the overlap matrix is the identity, so the secular determinant is
    $\det(H-E\mathbf{1})$.
  * The mechanism is the diagonal sign matrix $D=\operatorname{diag}(d)$ with
    $d_r=+1$ on A and $d_r=-1$ on B.  Bond crossing gives $d_i d_j=-1$ on every
    bond, hence $DHD=H(\alpha,-\beta)$ and $H(\alpha,-\beta)=2\alpha\mathbf{1}-H$.
    The coefficient pairing follows from $H(Dc)=D(H(\alpha,-\beta)c)$; the
    spectral pairing follows from the determinant identity
    $\det(H-(\alpha-\lambda\beta)\mathbf{1})
      =(-1)^{|V|}\det(H-(\alpha+\lambda\beta)\mathbf{1})$.
  * The card's hypotheses are explicit structure fields, not hidden typeclass
    assumptions: `side`, `bond`, `bond_symm`, `bond_cross`.  The projections and
    an instantiation (allyl) are exported, so the theorem is not asserted
    unconditionally for a fixed model.
  * The card's exclusions are checked: cyclopropenyl is not bipartite, and its
    bare Hückel model violates the pairing conclusion at $\alpha=0,\beta=1$.
  * No molecular-specific spectral data are assumed; allyl and cyclopropenyl are
    examples only.

  Scope notes / 范围说明:
  * The card requires zero overlap and uniform $\alpha,\beta$; both are built
    into `huckelMatrix` and `secDet`.  No additional physical premise (e.g. a
    sign convention for $\beta$, a filling rule, a molecule-specific parameter
    set) is used by the main theorem.  The $\beta<0$ convention appears only in
    the illustrative kernel `SpectralModel` instance.
  * Nonzero $\lambda$ levels are shown to be distinct when $\lambda\ne0$ and
    $\beta\ne0$; the self-paired case $\lambda=0$ is recorded as the fixed point
    $\alpha+0\cdot\beta=\alpha-0\cdot\beta$.  Existence of eigenvalues is not
    asserted separately: the pairing is a statement about roots of the secular
    determinant (and, equivalently, about nonzero LCAO vectors), exactly as in
    the card.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Spectral` (which transitively provides
  `Units` and `Dimensions`); the umbrella `Mathlib` module is deliberately
  avoided.  The artifact contains no placeholder proof and no custom
  foundational declaration.
-/
import Statements
