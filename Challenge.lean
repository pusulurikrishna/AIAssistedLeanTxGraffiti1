module

public import TxGraffiti1.Defs

@[expose] public section

/-!
# TxGraffiti Conjecture 1 benchmark

This module is the small statement surface intended for Palomar Comparator.
It imports `TxGraffiti1.Defs` (which reproduces the exact `SimpleGraph`
definitions of `annihilationNumber` and `residue` from
`FormalConjecturesForMathlib`) together with the unproved statement of
`tx_graffiti_conjecture_1` (`arXiv:2507.17780`, Conjecture 1).
`Solution.lean` supplies the matching machine-checked proof using only the
three standard Lean axioms.
-/

namespace TxGraffiti1Challenge

open SimpleGraph

/-- TxGraffiti Conjecture 1 (`arXiv:2507.17780`, proved by C. Gupta in `arXiv:2606.29553`):
for every connected finite graph `G` with `Δ(G) ≥ 2`,
`(a(G) + R(G)) / Δ(G) ≤ α(G)`. -/
theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + SimpleGraph.residue G : ℝ) / G.maxDegree ≤ G.indepNum := by
  sorry

end TxGraffiti1Challenge
