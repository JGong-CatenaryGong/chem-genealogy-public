/-
# Hosoya index recurrences for paths and cycles (card `TH-000150`)

Entry point of the formalization.  For a finite simple graph `G`, `Hosoya.hosoyaIndex G`
counts the matchings of `G`, the empty matching included exactly once.  Conditioning on the
last edge gives the path recurrence `Z(Pₙ) = Z(Pₙ₋₁) + Z(Pₙ₋₂)`, whose solution with
`Z(P₀) = Z(P₁) = 1` is `Z(Pₙ) = Fₙ₊₁`; conditioning on the closing edge `{0, n-1}` of the cycle
gives `Z(Cₙ) = Z(Pₙ) + Z(Pₙ₋₂) = Fₙ₊₁ + Fₙ₋₁ = Lₙ`.

The formalization separates two layers.  `Hosoya.chainMatchFrom a k` counts the matchings inside
`k` consecutive edge slots `{a,a+1}, …, {a+k-1,a+k}` of the infinite path on `ℕ`; all
combinatorial work (the recurrence and its solution) happens there, and a transport lemma along
`Sym2.map (Fin.val)` carries the count to `Pₙ` and `Cₙ`.  No weighted graphs and no
maximum-cardinality restriction are treated: the counts are over *all* matchings.
-/
import Proofs

namespace Hosoya

/-- Card `TH-000150`, path clause: `Z(Pₙ) = Fₙ₊₁`, with `F₁ = F₂ = 1`. -/
theorem hosoya_path_theorem (n : ℕ) : hosoyaIndex (pathGraph n) = Nat.fib (n + 1) :=
  hosoyaIndex_pathGraph n

/-- Card `TH-000150`, cycle clause: for `n ≥ 3`, `Z(Cₙ) = Lₙ` with `Lₙ = Fₙ₋₁ + Fₙ₊₁`
(`L₁ = 1`, `L₂ = 3`). -/
theorem hosoya_cycle_theorem (n : ℕ) (hn : 3 ≤ n) :
    hosoyaIndex (cycleGraph n) = lucas n :=
  hosoyaIndex_cycleGraph_lucas n hn

/-- Card `TH-000150`, assembled card statement: the two base cases, the empty matching counted
once, the path recurrence with its Fibonacci solution, and the cycle split with its Lucas
solution. -/
theorem hosoya_theorem :
    PathBaseStatement ∧ EmptyMatchingStatement ∧ PathRecurrenceStatement ∧
      PathFibStatement ∧ CycleSplitStatement ∧ CycleLucasStatement :=
  ⟨pathBase, emptyMatching, pathRecurrence, pathFib, cycleSplit, cycleLucas⟩

end Hosoya
