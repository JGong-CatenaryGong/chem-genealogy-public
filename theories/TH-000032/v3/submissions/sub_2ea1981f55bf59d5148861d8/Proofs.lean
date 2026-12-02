/-
  Theory TH-000032 — Kasha Rule (Kasha 规则)
  Proofs hub module / 证明枢纽模块.

  Theory Card (statement_en): For a level system with nonnegative radiative
  rates rad_n and internal-conversion rates ic_n, and positive total decay
  rad_n+ic_n for 1≤n≤N, define the upper-level emission yield as the sum of
  emission contributions from levels above the lowest emitting level. Kasha
  behavior holds if and only if every upper-level radiative rate is zero;
  equivalently upperYield=0.

  Theory Card (statement_zh): 对具有非负辐射率 rad_n 与内转换率 ic_n 的能级体系，
  若 1≤n≤N 时总衰变率 rad_n+ic_n 均为正，则把高能级发射产额定义为最低发射能级
  以上各能级发射贡献之和。Kasha 行为成立当且仅当所有高能级辐射率为零，等价地
  upperYield=0。

  `Proofs.Basic` contains the complete proof infrastructure: the structure-free
  core `yieldsSum_eq_zero_iff` (the unwrapped form of the criterion, with every
  hypothesis an explicit argument), the lemmas on total decay rates, emission
  contributions and upper-level emission yields, the criterion relative to an
  arbitrary reference level, and the existence and uniqueness of the lowest
  emitting level. This hub module re-exports it; the card-level primary theorem
  `upperYield_eq_zero_iff`, its equivalent forms, and the concrete
  non-triviality witnesses are stated in `Statements`.

  No new physical premise is introduced here.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
