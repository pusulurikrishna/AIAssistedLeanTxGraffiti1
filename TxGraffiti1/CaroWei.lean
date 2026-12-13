module

public import TxGraffiti1.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Caro–Wei lower bound on the independence number

Proves `caro_wei_le_indepNum`: for any finite simple graph `G`,
`∑ v, 1 / (G.degree v + 1 : ℝ) ≤ G.indepNum`.
-/

namespace TxGraffiti1.CaroWei

open SimpleGraph

/-- The Caro–Wei sum `∑ v, 1 / (deg(v) + 1)`. -/
noncomputable def caroWeiSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ)

/-- Degree in an induced subgraph is at most degree in the ambient graph. -/
lemma degree_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (u : {x : V // x ∈ S}) :
    (G.induce S).degree u ≤ G.degree u.1 := by
  classical
  have hsub : ((G.induce S).neighborFinset u).image Subtype.val ⊆ G.neighborFinset u.1 := by
    intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨⟨x, hx⟩, hxu, rfl⟩
    rw [mem_neighborFinset] at hxu ⊢
    exact hxu
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
  rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  exact hcard

/-- Adding vertex `v` to any independent set of `G.induce {u | u ≠ v ∧ ¬ G.Adj v u}`
gives an independent set in `G`, hence `1 + (G.induce S).indepNum ≤ G.indepNum`. -/
lemma one_add_indepNum_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    1 + (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}).indepNum ≤ G.indepNum := by
  classical
  let S : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  obtain ⟨t, htN⟩ := (G.induce S).exists_isNIndepSet_indepNum
  have htIndep : (G.induce S).IsIndepSet (t : Set {x : V // x ∈ S}) := htN.isIndepSet
  have htCard : t.card = (G.induce S).indepNum := htN.card_eq
  let t' : Finset V := insert v (t.image Subtype.val)
  have hv_not_mem : v ∉ t.image Subtype.val := by
    intro hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨⟨x, hx⟩, _, hxv⟩
    exact hx.1 hxv
  have ht'_indep : G.IsIndepSet (t' : Set V) := by
    intro x hx y hy hxy
    simp only [t', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with hxv | ⟨⟨a, ha⟩, hat, hax⟩
    · subst hxv
      rcases hy with hyv | ⟨⟨b, hb⟩, hbt, hby⟩
      · exact (hxy hyv.symm).elim
      · subst hby; exact hb.2
    · subst hax
      rcases hy with hyv | ⟨⟨b, hb⟩, hbt, hby⟩
      · subst hyv; exact fun h => ha.2 h.symm
      · subst hby
        have hab : (⟨a, ha⟩ : {x : V // x ∈ S}) ≠ ⟨b, hb⟩ := fun heq =>
          hxy (congrArg Subtype.val heq)
        exact htIndep hat hbt hab
  have ht'_card : t'.card = 1 + (G.induce S).indepNum := by
    rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_image_of_injective _ Subtype.val_injective,
      htCard, Nat.add_comm]
  rw [← ht'_card]
  exact ht'_indep.card_le_indepNum

private lemma caro_wei_le_indepNum_aux :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → caroWeiSum G ≤ G.indepNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hn
    by_cases hEmpty : IsEmpty V
    · simp [caroWeiSum]
    · have : Nonempty V := not_isEmpty_iff.mp hEmpty
      obtain ⟨v, hv_min⟩ := G.exists_minimal_degree_vertex
      let S : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
      let _ : DecidablePred (· ∈ S) := Classical.decPred _
      let Nv : Finset V := insert v (G.neighborFinset v)
      let Sf : Finset V := Finset.univ.filter (· ∈ S)
      have hdisj : Disjoint Nv Sf := by
        rw [Finset.disjoint_left]
        intro u huN huS
        rw [Finset.mem_filter] at huS
        simp only [Nv, Finset.mem_insert, mem_neighborFinset] at huN
        rcases huN with rfl | hadj
        · exact huS.2.1 rfl
        · exact huS.2.2 hadj
      have hunion : Nv ∪ Sf = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Nv, Sf, Finset.mem_insert, mem_neighborFinset,
          Finset.mem_filter, Finset.mem_univ, true_and, S, Set.mem_ofPred_eq]
        constructor
        · intro _; trivial
        · intro _
          by_cases huv : u = v
          · left; left; exact huv
          · by_cases hadj : G.Adj v u
            · left; right; exact hadj
            · right; exact ⟨huv, hadj⟩
      have hsplit : caroWeiSum G =
          (∑ u ∈ Nv, (1 : ℝ) / (G.degree u + 1 : ℝ)) +
          (∑ u ∈ Sf, (1 : ℝ) / (G.degree u + 1 : ℝ)) := by
        unfold caroWeiSum
        rw [← Finset.sum_union hdisj, hunion]
      have hNv_card : Nv.card = G.degree v + 1 := by
        have hv_notin : v ∉ G.neighborFinset v := fun hv =>
          G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hv)
        rw [Finset.card_insert_of_notMem hv_notin, G.card_neighborFinset_eq_degree]
      have hv_le : ∀ u : V, G.degree v ≤ G.degree u := by
        intro u
        rw [← hv_min]
        exact G.minDegree_le_degree u
      have hNv_bound : (∑ u ∈ Nv, (1 : ℝ) / (G.degree u + 1 : ℝ)) ≤ 1 := by
        have hterm : ∀ u ∈ Nv, (1 : ℝ) / (G.degree u + 1 : ℝ) ≤ 1 / (G.degree v + 1 : ℝ) := by
          intro u _
          have hdeg : (G.degree v : ℝ) + 1 ≤ G.degree u + 1 := by
            exact_mod_cast Nat.add_le_add_right (hv_le u) 1
          have hpos : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
          exact one_div_le_one_div_of_le hpos hdeg
        calc (∑ u ∈ Nv, (1 : ℝ) / (G.degree u + 1 : ℝ))
            ≤ ∑ _u ∈ Nv, (1 : ℝ) / (G.degree v + 1 : ℝ) := Finset.sum_le_sum hterm
          _ = (Nv.card : ℝ) * (1 / (G.degree v + 1 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := by
              rw [hNv_card]
              have hne : ((G.degree v : ℝ) + 1) ≠ 0 := by positivity
              push_cast
              rw [mul_one_div, div_self hne]
      have hSf_eq : (∑ u ∈ Sf, (1 : ℝ) / (G.degree u + 1 : ℝ)) =
          ∑ u : {x : V // x ∈ S}, (1 : ℝ) / (G.degree u.1 + 1 : ℝ) := by
        refine Finset.sum_subtype Sf (fun x => ?_) (fun u => (1 : ℝ) / (G.degree u + 1 : ℝ))
        simp [Sf]
      have hSf_le_induce : (∑ u : {x : V // x ∈ S}, (1 : ℝ) / (G.degree u.1 + 1 : ℝ)) ≤
          caroWeiSum (G.induce S) := by
        unfold caroWeiSum
        refine Finset.sum_le_sum fun u _ => ?_
        have hdeg : ((G.induce S).degree u : ℝ) + 1 ≤ G.degree u.1 + 1 := by
          exact_mod_cast Nat.add_le_add_right (degree_induce_le G S u) 1
        have hpos : (0 : ℝ) < ((G.induce S).degree u : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hpos hdeg
      have hcard_lt : Fintype.card {x : V // x ∈ S} < n := by
        rw [← hn]
        have hsub : Sf ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, ?_⟩
          intro heq
          have hv : v ∈ Sf := by rw [heq]; exact Finset.mem_univ v
          rw [Finset.mem_filter] at hv
          exact hv.2.1 rfl
        have hcard_sf : Fintype.card {x : V // x ∈ S} = Sf.card := by
          simp [Sf, Fintype.card_subtype]
        rw [hcard_sf]
        simpa using Finset.card_lt_card hsub
      have hIH := ih (Fintype.card {x : V // x ∈ S}) hcard_lt {x : V // x ∈ S}
        (G.induce S) rfl
      have hIndep := one_add_indepNum_induce_le G v
      have hIndepR : (1 : ℝ) + ((G.induce S).indepNum : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast hIndep
      linarith

/-- Caro–Wei bound: `∑ v, 1 / (deg(v) + 1) ≤ α(G)`. -/
theorem caro_wei_le_indepNum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    caroWeiSum G ≤ G.indepNum :=
  caro_wei_le_indepNum_aux (Fintype.card V) V G rfl

end TxGraffiti1.CaroWei
