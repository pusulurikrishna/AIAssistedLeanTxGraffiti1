module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# TxGraffiti Conjecture 1 benchmark

This module is the self-contained statement surface intended for Palomar Comparator
(importing only Mathlib). It inlines the `SimpleGraph` definitions of
`degreeMultiset`, `annihilationNumber`, `havelHakimiStep`, `residueAux`, and
`residue` matching `TxGraffiti1/Defs.lean` and `FormalConjecturesForMathlib`,
together with the unproved statement of `tx_graffiti_conjecture_1` (`arXiv:2507.17780`,
Conjecture 1). `Solution.lean` supplies the matching machine-checked proof using only
the three standard Lean axioms.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The annihilation number of a graph: the maximum number of vertex degrees whose
sum does not exceed the number of edges. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI limit := G.edgeFinset.card
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

/-- One step of the Havel–Hakimi reduction on a non-increasing degree list. -/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    let (to_decrement, remaining) := rest.splitAt d
    let decremented := to_decrement.map (· - 1)
    (decremented ++ remaining).mergeSort (· ≥ ·)

theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length :=
  (List.length_mergeSort _).trans <|
    (List.length_append).trans <|
      (congrArg (· + (rest.splitAt d).2.length) (List.length_map _)).trans <|
        (List.length_append.symm.trans <|
          congrArg List.length <|
            (congrArg (fun p : List ℕ × List ℕ => p.1 ++ p.2) (@List.splitAt_eq ℕ d rest)).trans
              (List.take_append_drop d rest))

/-- Recursive Havel–Hakimi zero-count on a non-increasing degree list. -/
def residueAux : List ℕ → ℕ
  | [] => 0
  | 0 :: s => 1 + s.length
  | d :: rest => residueAux (havelHakimiStep (d :: rest))
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

/-- The Havel–Hakimi residue of a graph `G`. -/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

end SimpleGraph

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
