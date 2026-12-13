module

public import TxGraffiti1.TxGraffiti1Unconditional

@[expose] public section

/-!
# Solution to the TxGraffiti Conjecture 1 benchmark

Provides the machine-checked proof of `TxGraffiti1Challenge.tx_graffiti_conjecture_1`
matching `Challenge.lean` with standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace TxGraffiti1Challenge

open SimpleGraph

theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + SimpleGraph.residue G : ℝ) / G.maxDegree ≤ G.indepNum :=
  TxGraffiti1.TxGraffiti1Unconditional.tx_graffiti_conjecture_1 V G hConn hDeg

end TxGraffiti1Challenge
