module

public import TxGraffiti1.Defs
public import TxGraffiti1.CaroWei
public import TxGraffiti1.GuptaBound
public import TxGraffiti1.ResidueBound

@[expose] public section

/-!
# Unconditional proof of TxGraffiti Conjecture 1

Combines:
1. `TxGraffiti1.ResidueBound.residue_le_indepNum`: `residue G ≤ indepNum G` (Havel–Hakimi).
2. `TxGraffiti1.GuptaBound.annihilationNumber_le_indepNum_of_connected_maxDegree_two`:
   `annihilationNumber G ≤ indepNum G` for connected graphs with `maxDegree G = 2`.
3. `TxGraffiti1.GuptaBound.gupta_annihilation_caro_wei` together with
   `TxGraffiti1.CaroWei.caro_wei_le_indepNum`:
   `annihilationNumber G ≤ ((maxDegree G + 1) / 2) * indepNum G` when `maxDegree G ≥ 1`.

Splitting on `G.maxDegree = 2` versus `3 ≤ G.maxDegree` gives
`(G.annihilationNumber + G.residue : ℝ) / G.maxDegree ≤ G.indepNum`
for all connected finite simple graphs with `2 ≤ G.maxDegree`, using zero
external hypotheses or axioms beyond Lean's standard three.
-/

namespace TxGraffiti1.TxGraffiti1Unconditional

open SimpleGraph
open TxGraffiti1.CaroWei
open TxGraffiti1.GuptaBound
open TxGraffiti1.ResidueBound

/-- Re-exported Gupta annihilation bound via Caro–Wei sum:
for `1 ≤ G.maxDegree`, `(G.annihilationNumber : ℝ) ≤ ((G.maxDegree + 1 : ℝ) / 2) * caroWeiSum G`. -/
theorem gupta_annihilation_caro_wei {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hDeg : 1 ≤ G.maxDegree) :
    (G.annihilationNumber : ℝ) ≤ ((G.maxDegree + 1 : ℝ) / 2) * caroWeiSum G :=
  TxGraffiti1.GuptaBound.gupta_annihilation_caro_wei G hDeg

/-- Unconditional formal proof of TxGraffiti Conjecture 1 (`arXiv:2507.17780`, Conjecture 1;
proved by C. Gupta in `arXiv:2606.29553`). -/
theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + SimpleGraph.residue G : ℝ) / G.maxDegree ≤ G.indepNum := by
  have hResNat : SimpleGraph.residue G ≤ G.indepNum := residue_le_indepNum G
  have hRes : (SimpleGraph.residue G : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hResNat
  have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast (by omega : 0 < G.maxDegree)
  rw [div_le_iff₀ hΔpos]
  by_cases hDeg2 : G.maxDegree = 2
  · have hAnnNat : G.annihilationNumber ≤ G.indepNum :=
      annihilationNumber_le_indepNum_of_connected_maxDegree_two G hConn hDeg2
    have hAnn : (G.annihilationNumber : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hAnnNat
    have hΔeq : (G.maxDegree : ℝ) = 2 := by exact_mod_cast hDeg2
    rw [hΔeq]
    linarith
  · have hDeg3 : 3 ≤ G.maxDegree := by omega
    have hΔ3 : (3 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hDeg3
    have hAnnCW : (G.annihilationNumber : ℝ) ≤
        ((G.maxDegree + 1 : ℝ) / 2) * caroWeiSum G :=
      gupta_annihilation_caro_wei G (by omega)
    have hCW : caroWeiSum G ≤ (G.indepNum : ℝ) := caro_wei_le_indepNum G
    have hCoeffNonneg : 0 ≤ (G.maxDegree + 1 : ℝ) / 2 := by positivity
    have hAnn : (G.annihilationNumber : ℝ) ≤
        ((G.maxDegree + 1 : ℝ) / 2) * (G.indepNum : ℝ) :=
      le_trans hAnnCW (mul_le_mul_of_nonneg_left hCW hCoeffNonneg)
    have hCoeffLe : (G.maxDegree + 1 : ℝ) / 2 + 1 ≤ (G.maxDegree : ℝ) := by linarith
    have hIndepNonneg : 0 ≤ (G.indepNum : ℝ) := Nat.cast_nonneg _
    have hProd : ((G.maxDegree + 1 : ℝ) / 2 + 1) * (G.indepNum : ℝ) ≤
        (G.indepNum : ℝ) * (G.maxDegree : ℝ) := by
      rw [mul_comm (G.indepNum : ℝ) (G.maxDegree : ℝ)]
      exact mul_le_mul_of_nonneg_right hCoeffLe hIndepNonneg
    linarith

end TxGraffiti1.TxGraffiti1Unconditional
