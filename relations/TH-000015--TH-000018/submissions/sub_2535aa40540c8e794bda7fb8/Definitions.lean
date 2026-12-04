/-
  ChemRelation — Definitions for the relation probe between

    Left  : TH-000015 v3 — Competitive Inhibition (竞争性抑制, namespace `COMP`)
            accepted formalization submission `sub_38bb15332fcb696e7ca42ac2`,
            repo path `theories/TH-000015/v3/submissions/sub_38bb15332fcb696e7ca42ac2`,
            repo commit `e37b54cde1510bd147924d3e707503a63ba41378`.
            The accepted left artifact is itself a relation artifact; this probe
            uses only its embedded competitive-side declarations `COMP.*`
            (via the source-annotated interface copy `Proofs/LeftInterface`),
            never its noncompetitive or QSSA sides and never its own
            `ChemRelation.*` conclusions.

    Right : TH-000018 v3 — Mixed Inhibition (混合抑制, namespace `MIX`)
            accepted formalization submission `sub_2fb71d11b4b729bd24c6c4bc`,
            repo path `theories/TH-000018/v3/submissions/sub_2fb71d11b4b729bd24c6c4bc`,
            repo commit `19a44c32df4d33ad98d58bc7764c6d5adaea3e36`.
            Only its `MIX.*` interface declarations are used (via the
            source-annotated interface copy `Proofs/RightInterface`).

  Candidate space / 候选空间
  --------------------------
  The candidate space is the pair of card-level steady-state rate laws on the
  shared rate observable `v(S)`, compared after an explicit matched-parameter
  bridge:

  * left  : `COMP.competitiveRate V K S α = V·S/(α·K + S)`,
  * right : `MIX.rate V K S α β = V·S/(α·K + β·S)`.

  The right card's parameter `β` is *free* in its own theory.  The competitive
  slice is the parameter specialization `β = 1`; this is exactly the
  specialization the right card names "the competitive case is `β = 1`" and
  the left card names "the mixed-inhibition law with `β = 1`".  No other
  cross-theory identification is made.

  Symbol mapping / 符号映射
  -------------------------
  | left (`COMP`)        | right (`MIX`)       | meaning |
  |----------------------|---------------------|---------|
  | `V`                  | `V`                 | uninhibited maximum velocity, mol/(L·s) |
  | `K`                  | `K`                 | uninhibited Michaelis constant, mol/L |
  | `S`                  | `S`                 | substrate concentration, mol/L |
  | `α`                  | `α`                 | positive dimensionless inhibition factor |
  | —                    | `β`                 | positive dimensionless catalytic-turnover factor, fixed to `1` on the competitive slice |
  | `COMP.competitiveRate` | `MIX.rate` at `β = 1` | rate, mol/(L·s) |
  | `COMP.apparentVmax`  | `MIX.apparentVmax`  | apparent maximum velocity, `V/β` |
  | `COMP.apparentKm`    | `MIX.apparentKm`    | apparent Michaelis constant, `α·K/β` |

  Bridge premises / 桥前提
  ------------------------
  B1 (matched parameters): the two sides are compared at one positive
  `(V, K, α)`, one substrate concentration `S > 0` and in one coherent molar
  unit system.  In Lean this is the structure `MatchedParameterBridge`
  together with the single substrate argument `S` shared by both rate calls.

  B2 (competitive slice): `β = 1`.  In Lean this is the predicate
  `bridgePremise`, whose second component is `CompetitiveSlice β`.

  Neither Theory Card asserts B1 as a cross-theory identification; it is an
  explicit hypothesis of every comparison theorem below, never a global
  assumption.  B2 is the right card's own named competitive case and the left
  card's own stated specialization, but it too enters every slice theorem as
  an explicit hypothesis.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

/-- **Bridge B1 — matched parameter bridge.**  One positive uninhibited
maximum velocity `V`, one positive uninhibited Michaelis constant `K` and one
positive dimensionless factor `α`, used by both sides.  The substrate `S` is
not a field: every comparison theorem takes a single `S` and passes it to both
rate calls, so the two sides are necessarily compared at the same substrate
concentration.  All quantities are bare reals in one coherent molar unit
system; no unit conversion is performed.

This is an explicit hypothesis record, not an axiom: the positivity fields are
proofs, and every comparison theorem takes the record as a parameter. -/
structure MatchedParameterBridge where
  /-- Uninhibited maximum velocity `V` (mol/(L·s)). -/
  V : ℝ
  /-- Uninhibited Michaelis constant `K` (mol/L). -/
  K : ℝ
  /-- Positive dimensionless inhibition factor `α`. -/
  α : ℝ
  /-- `0 < V`. -/
  V_pos : 0 < V
  /-- `0 < K`. -/
  K_pos : 0 < K
  /-- `0 < α`. -/
  α_pos : 0 < α

/-- **Bridge B2 — the competitive slice.**  The right card's free positive
parameter `β` is fixed to `1`, the case both cards explicitly name as
competitive inhibition. -/
def CompetitiveSlice (β : ℝ) : Prop := β = 1

/-- **The full bridge premise.**  A positive substrate concentration and the
competitive slice `β = 1`.  This packs B1's substrate part and B2 into one
explicit hypothesis; the matched `V`, `K`, `α` are supplied by the
`MatchedParameterBridge` record. -/
def bridgePremise (_B : MatchedParameterBridge) (S β : ℝ) : Prop :=
  0 < S ∧ CompetitiveSlice β

/-- Left mapped rate: the competitive rate at the bridge's `V`, `K`, `α` and a
shared substrate `S`.  This definition makes the symbol mapping of the left
rate explicit. -/
def leftRate (B : MatchedParameterBridge) (S : ℝ) : ℝ :=
  COMP.competitiveRate B.V B.K S B.α

/-- Right mapped rate: the mixed rate at the bridge's `V`, `K`, `α`, the free
positive factor `β` and a shared substrate `S`.  This definition makes the
symbol mapping of the right rate explicit. -/
def rightRate (B : MatchedParameterBridge) (β S : ℝ) : ℝ :=
  MIX.rate B.V B.K S B.α β

/-- Left mapped apparent maximum velocity at the competitive slice. -/
def leftApparentVmax (B : MatchedParameterBridge) : ℝ :=
  COMP.apparentVmax B.V 1

/-- Right mapped apparent maximum velocity at the competitive slice. -/
def rightApparentVmax (B : MatchedParameterBridge) : ℝ :=
  MIX.apparentVmax B.V 1

/-- Left mapped apparent Michaelis constant at the competitive slice. -/
def leftApparentKm (B : MatchedParameterBridge) : ℝ :=
  COMP.apparentKm B.K B.α 1

/-- Right mapped apparent Michaelis constant at the competitive slice. -/
def rightApparentKm (B : MatchedParameterBridge) : ℝ :=
  MIX.apparentKm B.K B.α 1

/-- A concrete inhabited matched bridge used by the nonemptiness witnesses:
`V = 6`, `K = 2`, `α = 2` (dimensionless), in the coherent molar unit
system of both cards. -/
def demoBridge : MatchedParameterBridge where
  V := 6
  K := 2
  α := 2
  V_pos := by norm_num
  K_pos := by norm_num
  α_pos := by norm_num

end ChemRelation
