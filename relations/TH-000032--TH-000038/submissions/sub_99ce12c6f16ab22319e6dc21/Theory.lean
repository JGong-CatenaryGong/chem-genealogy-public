/-
  ChemRelation — root module for the relation between

  * TH-000032 "Kasha Rule" (Kasha 规则, namespace `Kasha`, version 3), and
  * TH-000038 "Stern-Volmer Quenching" (Stern–Volmer 猝灭理论, namespace
    `SternVolmer`, version 3).

  ## Verdict / 结论

  Under the explicit bridge premises B1–B4 the two accepted card-level
  statements compose into one quantitative statement that neither side states
  on its own:

  * `ChemRelation.Result` — for the lowest emitting level `s` of a Kasha
    level system `L` and a dynamic-quenching bridge `B`,
    [
      rac{Phi_0(s)}{Phi_q(s)}
        ;=; rac{k_0 + k_q q}{k_0}
        ;=; I_0/I,
      qquad k_0 = mathrm{rad}_s + mathrm{ic}_s,
    ]
    i.e. the left card's level quantum-yield ratio and the right card's
    Stern–Volmer intensity ratio are the *same number*; and the Kasha
    criterion — as a vanishing upper-level yield and as Kasha behavior — is
    *invariant* under dynamic quenching;
  * `ChemRelation.upperYield_scaled` — under the uniform-total-decay
    premise B4 the whole upper-level emission yield is reduced by that same
    factor;
  * `ChemRelation.boundary_uniformity_is_essential` and
    `ChemRelation.boundary_nonemitting_ratio_degenerates` — B4 is genuinely
    required, and the ratio form genuinely requires an emitting level;
  * `ChemRelation.distinguishability` — the two criteria are not
    interchangeable: the Kasha verdict does not move with the quencher
    concentration while the Stern–Volmer ratio does.

  The bridge is a formal composition device.  It does **not** assert that
  quenching is the physical cause of Kasha's rule, that any real molecule
  satisfies either criterion, or that the two theories can replace one
  another; the two quantities live in different models and are only related
  through the explicitly recorded bridge premises.

  ## Endpoints / 端点

  * left: TH-000032, version 3, accepted artifact submission
    `sub_2ea1981f55bf59d5148861d8`, repo commit
    `bfbfa18da006b1ccce11bc8633d7bddb7631c465`, namespace `Kasha`;
    declarations used include `Kasha.LevelSystem`,
    `Kasha.LevelSystem.emissionContribution`,
    `Kasha.LevelSystem.upperYield`,
    `Kasha.LevelSystem.IsLowestEmitting`, `Kasha.LevelSystem.KashaBehavior`,
    `Kasha.LevelSystem.upperYield_eq_zero_iff`,
    `Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt`,
    `Kasha.LevelSystem.emissionContribution_eq_zero_iff`, `Kasha.upperLevels`,
    and the concrete examples `Kasha.Examples.kashaSystem` /
    `Kasha.Examples.antiKashaSystem`.
  * right: TH-000038, version 3, accepted artifact submission
    `sub_d2e369141c46dba5fd34e9ae`, repo commit
    `4707142d96cfd511b2083d739f44aa113c25afdc`, namespace `SternVolmer`;
    declarations used include `SternVolmer.sternVolmerRatio`,
    `SternVolmer.sternVolmerConstant`, `SternVolmer.totalDecayRate`,
    `SternVolmer.sternVolmer_ratio_eq`,
    `SternVolmer.ratio_strictMono_of_pos`, and
    `SternVolmer.sternVolmerRatio`.

  Kernel compatibility: both accepted endpoints use kernel-1.0.0 and
  leanprover/lean4:v4.36.0 (mathlib v4.36.0); the right artifact imports
  `ChemLean.Kernel.Response`, the left artifact imports no kernel module.
  No cross-version module is mixed: both sides enter as source-annotated
  interface copies.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
