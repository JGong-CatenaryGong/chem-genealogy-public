/-
  ChemRelation — formal relation between
  TH-000038 Stern–Volmer Quenching (Stern–Volmer 猝灭理论) and
  TH-000101 Kramers–Kronig Causal Optical-Response Relations
  (Kramers–Kronig 因果光学响应关系).

  Relation kind: `conditionalComposition`.  Result status: `proved`.

  What is established / 建立的关系:
  under the explicit single-pole linewidth bridge `LorentzBridge`
  (`0 < k0`, `0 ≤ q`, `0 < Γ`, `Γ = k0 + kq*q`), the primary declaration
  `ChemRelation.Result` combines the two accepted interfaces:

  * the left endpoint's Stern–Volmer identity
    `I0/I = 1 + K_SV*q`, `K_SV = kq/k0`
    (`SternVolmer.sternVolmer_ratio_eq`);
  * the left endpoint's lifetime reading `τ0/τ(q)` equals the ratio of static
    dispersions `χ'_{k0}(0)/χ'_{Γ}(0)` of the single-pole causal responses with
    linewidths `k0` and `Γ = k0 + kq*q`;
  * the right endpoint's structural result
    `KKR.kramers_kronig_sector_split`, instantiated on the response with
    linewidth `Γ`: even dispersion, odd absorption, upper-half-plane
    boundedness;
  * the identification `staticDispersion Γ = chi_re 0` of that response in the
    right interface.

  What is NOT claimed / 未声称:
  * no physical equivalence of the two theories and no derivation of one from
    the other;
  * no identification of quencher concentration with optical frequency (the
    direct frequency embedding is explicitly refuted by
    `ChemRelation.no_KKR_dispersion_of_nontrivial_SV`, because a nonconstant
    affine line is not even);
  * no claim that the single-pole response satisfies the right endpoint's
    principal-value integral relations `KKR.BareKramersKronig`; only the
    structural sector split is used;
  * no static quenching, no accessible/inaccessible fluorophore mixtures, no
    measurement-noise or finite-band reconstruction claims.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of TH-000038
    (submission `sub_d2e369141c46dba5fd34e9ae`, commit
    `4707142d96cfd511b2083d739f44aa113c25afdc`), including
    `SternVolmer.sternVolmer_ratio_eq`;
  * `Proofs.RightInterface` — source-annotated interface copy of TH-000101
    (submission `sub_750224b48ef20fea4fc9a82f`, commit
    `4f9b8efc5d5180b746ef1b6584218a6abee1a203`), including
    `KKR.kramers_kronig_sector_split`;
  * `Definitions` — `lorentzSusceptibility`, `staticDispersion`,
    `staticDispersionRatio`, `LorentzBridge`, `svEvenPart`, `svOddPart`;
  * `Proofs` — structural properties of the single-pole response, the
    static-dispersion identity, the even/odd sectors, and the direct-embedding
    no-go theorem;
  * `Statements` — primary declaration `ChemRelation.Result` and the concrete
    witnesses/exclusions in `ChemRelation.Examples`.

  Both accepted artifacts declare module `Theory`, so they cannot be imported
  simultaneously without a module-name clash.  Relation discipline v2 section 3
  permits the source-annotated interface copies used here; the copied
  declaration names, signatures, statements and proof texts are unchanged.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No blanket `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide`, or `unsafe`.
-/
import Statements
