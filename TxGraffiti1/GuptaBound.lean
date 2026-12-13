module

public import TxGraffiti1.CaroWei
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic

@[expose] public section

/-!
# Gupta's Annihilation–Caro–Wei Bound and Degree-2 Analysis

Proves:
1. `gupta_annihilation_caro_wei`: for any finite simple graph `G` with `1 ≤ G.maxDegree`,
   `(G.annihilationNumber : ℝ) ≤ ((G.maxDegree + 1 : ℝ) / 2) * caroWeiSum G`
   (`arXiv:2606.29553`, Theorem 1).
2. `card_le_edgeFinset_card_add_one`: for any connected finite simple graph `G`,
   `Fintype.card V ≤ G.edgeFinset.card + 1`.
3. `annihilationNumber_le_indepNum_of_connected_maxDegree_two`: for connected `G` with
   `G.maxDegree = 2`, `G.annihilationNumber ≤ G.indepNum`.
-/

namespace TxGraffiti1.GuptaBound

open SimpleGraph TxGraffiti1.CaroWei

private lemma multiset_sum_map_le {α : Type*} (M : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ M, f x ≤ g x) :
    (M.map f).sum ≤ (M.map g).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    have ha : f a ≤ g a := h a (by simp)
    have hm : (m.map f).sum ≤ (m.map g).sum := ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith

private lemma multiset_sum_map_le_nat {α : Type*} (M : Multiset α) (f g : α → ℕ)
    (h : ∀ x ∈ M, f x ≤ g x) :
    (M.map f).sum ≤ (M.map g).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    have ha : f a ≤ g a := h a (by simp)
    have hm : (m.map f).sum ≤ (m.map g).sum := ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    omega

private lemma multiset_map_linear (M : Multiset ℕ) (c₁ c₂ : ℝ) :
    (M.map (fun k : ℕ => c₁ - (k : ℝ) * c₂)).sum = c₁ * M.card - (M.sum : ℝ) * c₂ := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    rw [ih]
    ring

private lemma multiset_count_eq_filter_card {α : Type*} (M : Multiset α) (f : α → ℕ)
    (c : ℕ) [DecidablePred (fun x => f x = c)] :
    (M.map f).count c = (M.filter (fun x => f x = c)).card := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    by_cases ha : f a = c
    · simp [ha, ih, Multiset.count_cons_self]
    · simp [ha, ih, Multiset.count_cons_of_ne (Ne.symm ha)]

/-- Pointwise algebraic inequality `2/(Δ+1) - k/(Δ*(Δ+1)) ≤ 1/(k+1)` for `0 ≤ k ≤ Δ`, `1 ≤ Δ`. -/
lemma pointwise_caro_wei_ineq {k Δ : ℕ} (hk : k ≤ Δ) (hΔ : 1 ≤ Δ) :
    (2 : ℝ) / (Δ + 1 : ℝ) - (k : ℝ) / ((Δ : ℝ) * (Δ + 1 : ℝ)) ≤ (1 : ℝ) / (k + 1 : ℝ) := by
  have hpolyZ : 0 ≤ ((Δ : ℤ) - k) * ((Δ : ℤ) - k - 1) := by
    by_cases heq : k = Δ
    · subst heq; simp
    · have h1 : (0 : ℤ) ≤ Δ - k := by omega
      have h2 : (0 : ℤ) ≤ Δ - k - 1 := by omega
      exact mul_nonneg h1 h2
  have hpolyR : (0 : ℝ) ≤ ((Δ : ℝ) - k) * ((Δ : ℝ) - k - 1) := by exact_mod_cast hpolyZ
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h1 : (Δ : ℝ) ≠ 0 := by linarith
  have h2 : ((Δ : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [sub_le_iff_le_add]
  have hid : (2 : ℝ) / ((Δ : ℝ) + 1) =
      (2 * (Δ : ℝ) * ((k : ℝ) + 1)) / ((Δ : ℝ) * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) := by
    field_simp [h1, h2, h3]
  have hid2 : (1 : ℝ) / ((k : ℝ) + 1) + (k : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + 1)) =
      ((Δ : ℝ) * ((Δ : ℝ) + 1) + (k : ℝ) * ((k : ℝ) + 1)) /
        ((Δ : ℝ) * ((Δ : ℝ) + 1) * ((k : ℝ) + 1)) := by
    field_simp [h1, h2, h3]
  rw [hid, hid2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-- **Gupta's Theorem 1** (`arXiv:2606.29553`): For any graph with `1 ≤ G.maxDegree`,
`a(G) ≤ ((Δ(G) + 1) / 2) * W(G)`. -/
theorem gupta_annihilation_caro_wei {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hDeg : 1 ≤ G.maxDegree) :
    (G.annihilationNumber : ℝ) ≤ ((G.maxDegree + 1 : ℝ) / 2) * caroWeiSum G := by
  classical
  let degs := degreeMultiset G
  let cand := (Finset.Iic degs).filter (fun S => Multiset.sum S ≤ G.edgeFinset.card)
  have hcand_ne : cand.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Multiset.zero_le _), ?_⟩⟩
    simp
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup cand hcand_ne Multiset.card
  have hS_le : S ≤ degs := Finset.mem_Iic.mp (Finset.mem_filter.mp hS_mem).1
  have hS_sum : S.sum ≤ G.edgeFinset.card := (Finset.mem_filter.mp hS_mem).2
  have ha_eq : G.annihilationNumber = S.card := by
    unfold annihilationNumber
    exact hS_eq
  let T := degs - S
  have hST : S + T = degs := add_tsub_cancel_of_le hS_le
  have hsum_degs : degs.sum = 2 * G.edgeFinset.card := by
    unfold degs degreeMultiset
    have h1 : (Finset.univ.val.map fun v => G.degree v).sum = ∑ v : V, G.degree v := rfl
    rw [h1]
    exact G.sum_degrees_eq_twice_card_edges
  have hsum_ST : S.sum + T.sum = 2 * G.edgeFinset.card := by
    rw [← Multiset.sum_add, hST, hsum_degs]
  have hS_le_T : S.sum ≤ T.sum := by omega
  have hT_le_degs : T ≤ degs := tsub_le_self
  have hT_bound : T.sum ≤ G.maxDegree * T.card := by
    have hall : ∀ k ∈ T, k ≤ G.maxDegree := by
      intro k hk
      have hk' : k ∈ degs := Multiset.subset_of_le hT_le_degs hk
      simp only [degs, degreeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and] at hk'
      rcases hk' with ⟨v, rfl⟩
      exact G.degree_le_maxDegree v
    calc T.sum = (T.map id).sum := by simp
      _ ≤ (T.map (fun _ => G.maxDegree)).sum := multiset_sum_map_le_nat T id _ hall
      _ = G.maxDegree * T.card := by simp [Nat.mul_comm]
  have hS_boundR : (S.sum : ℝ) ≤ (G.maxDegree : ℝ) * T.card := by
    exact_mod_cast le_trans hS_le_T hT_bound
  have hW_eq : caroWeiSum G = (degs.map (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))).sum := by
    unfold caroWeiSum degs degreeMultiset
    rw [Multiset.map_map]
    rfl
  have hW_split : caroWeiSum G =
      (S.map (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))).sum +
      (T.map (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))).sum := by
    rw [hW_eq, ← hST, Multiset.map_add, Multiset.sum_add]
  have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hT_W : (T.card : ℝ) / ((G.maxDegree : ℝ) + 1) ≤
      (T.map (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))).sum := by
    have hall : ∀ k ∈ T, (1 : ℝ) / ((G.maxDegree : ℝ) + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k hk
      have hk' : k ∈ degs := Multiset.subset_of_le hT_le_degs hk
      simp only [degs, degreeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and] at hk'
      rcases hk' with ⟨v, rfl⟩
      have hle : (G.degree v : ℝ) + 1 ≤ (G.maxDegree : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (G.degree_le_maxDegree v) 1
      exact one_div_le_one_div_of_le (by positivity) hle
    calc (T.card : ℝ) / ((G.maxDegree : ℝ) + 1)
        = (T.map (fun _ => (1 : ℝ) / ((G.maxDegree : ℝ) + 1))).sum := by
            simp [div_eq_mul_inv]
      _ ≤ (T.map (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))).sum :=
            multiset_sum_map_le T _ _ hall
  have hS_W : (2 : ℝ) * S.card / ((G.maxDegree : ℝ) + 1) -
      (S.sum : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) ≤
      (S.map (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))).sum := by
    have hall : ∀ k ∈ S,
        (2 : ℝ) / ((G.maxDegree : ℝ) + 1) -
          (k : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) ≤
        (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k hk
      have hk' : k ∈ degs := Multiset.subset_of_le hS_le hk
      simp only [degs, degreeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and] at hk'
      rcases hk' with ⟨v, rfl⟩
      exact pointwise_caro_wei_ineq (G.degree_le_maxDegree v) hDeg
    have hsum := multiset_sum_map_le S
      (fun k : ℕ => (2 : ℝ) / ((G.maxDegree : ℝ) + 1) -
        (k : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)))
      (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) hall
    have hsimp : (S.map (fun k : ℕ => (2 : ℝ) / ((G.maxDegree : ℝ) + 1) -
        (k : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)))).sum =
        (2 : ℝ) * S.card / ((G.maxDegree : ℝ) + 1) -
        (S.sum : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) := by
      have hlin := multiset_map_linear S
        ((2 : ℝ) / ((G.maxDegree : ℝ) + 1))
        ((1 : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)))
      have hfn : (fun k : ℕ => (2 : ℝ) / ((G.maxDegree : ℝ) + 1) -
          (k : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1))) =
          (fun k : ℕ => (2 : ℝ) / ((G.maxDegree : ℝ) + 1) -
            (k : ℝ) * ((1 : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)))) := by
        ext k; ring
      rw [hfn, hlin]
      ring
    rwa [hsimp] at hsum
  have hcancel : (T.card : ℝ) / ((G.maxDegree : ℝ) + 1) -
      (S.sum : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) ≥ 0 := by
    have hΔpos1 : (0 : ℝ) < (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) := by positivity
    have hmul : (S.sum : ℝ) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) ≤
        (T.card : ℝ) / ((G.maxDegree : ℝ) + 1) := by
      have hne : (G.maxDegree : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast hDeg
        linarith
      have h1 : (T.card : ℝ) / ((G.maxDegree : ℝ) + 1) =
          ((G.maxDegree : ℝ) * T.card) / ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1)) := by
        field_simp [hne]
      rw [h1]
      exact div_le_div_of_nonneg_right hS_boundR (le_of_lt hΔpos1)
    linarith
  have hW_ge : (2 : ℝ) * S.card / ((G.maxDegree : ℝ) + 1) ≤ caroWeiSum G := by
    rw [hW_split]
    linarith
  rw [ha_eq]
  rw [div_le_iff₀ hΔpos] at hW_ge
  linarith

/-! ### Part 2: Connected graphs and `Δ = 2` analysis -/

private lemma walk_exit_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (S : Finset V)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab pbc ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

/-- Every connected finite graph satisfies `|V| ≤ |E| + 1`. -/
theorem card_le_edgeFinset_card_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨v₀⟩ := hConn.nonempty
  have hgrow : ∀ k : ℕ, ∀ (S : Finset V) (E : Finset (Sym2 V)),
      S.Nonempty → E ⊆ G.edgeFinset →
      (∀ e ∈ E, ∀ z ∈ e, z ∈ S) →
      S.card ≤ E.card + 1 →
      (Finset.univ \ S).card = k →
      Fintype.card V ≤ G.edgeFinset.card + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S E hSne hE_sub hE_in hcard hk
      by_cases hfull : S = Finset.univ
      · subst hfull
        have hEc : E.card ≤ G.edgeFinset.card := Finset.card_le_card hE_sub
        simpa using le_trans hcard (Nat.add_le_add_right hEc 1)
      · have hex : (Finset.univ \ S).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro he
          apply hfull
          ext x
          constructor
          · intro _; exact Finset.mem_univ x
          · intro hx
            by_contra hxS
            have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
            rw [he] at this
            exact Finset.notMem_empty x this
        obtain ⟨u, hu⟩ := hSne
        obtain ⟨w, hw⟩ := hex
        rw [Finset.mem_sdiff] at hw
        obtain ⟨p⟩ := hConn u w
        obtain ⟨x, hxS, y, hyS, hxy⟩ := walk_exit_edge p S hu hw.2
        let S' := insert y S
        let E' := insert s(x, y) E
        have he_mem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
        have he_not : s(x, y) ∉ E := fun h => hyS (hE_in s(x, y) h y (by simp))
        have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hyS
        have hE'_card : E'.card = E.card + 1 := Finset.card_insert_of_notMem he_not
        have hlt : (Finset.univ \ S').card < k := by
          rw [← hk]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert y S), ?_⟩
          intro heq
          have hy_in : y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS⟩
          rw [← heq] at hy_in
          exact (Finset.mem_sdiff.mp hy_in).2 (Finset.mem_insert_self y S)
        refine ih (Finset.univ \ S').card hlt S' E' ⟨y, Finset.mem_insert_self y S⟩ ?_ ?_ ?_ rfl
        · exact Finset.insert_subset_iff.mpr ⟨he_mem, hE_sub⟩
        · intro e he z hz
          rcases Finset.mem_insert.mp he with rfl | heE
          · simp only [Sym2.mem_iff] at hz
            rcases hz with hzx | hzy
            · rw [hzx]; exact Finset.mem_insert_of_mem hxS
            · rw [hzy]; exact Finset.mem_insert_self y S
          · exact Finset.mem_insert_of_mem (hE_in e heE z hz)
        · omega
  exact hgrow (Finset.univ \ {v₀}).card {v₀} ∅ ⟨v₀, Finset.mem_singleton_self v₀⟩
    (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim) (by simp) rfl

private lemma two_mul_indepNum_of_le_two_not_regular :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = n →
      (∀ v, H.degree v ≤ 2) →
      (∀ (S : Finset V), S.Nonempty → (∀ v ∈ S, ∀ u, H.Adj v u → u ∈ S) →
        ∃ v ∈ S, H.degree v ≤ 1) →
      n ≤ 2 * H.indepNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ H _ hn hdeg_le hno_reg
    by_cases hEmpty : IsEmpty V
    · have : n = 0 := by rw [← hn, Fintype.card_eq_zero]
      subst this; simp
    · have : Nonempty V := not_isEmpty_iff.mp hEmpty
      obtain ⟨v, _, hv1⟩ := hno_reg Finset.univ Finset.univ_nonempty (fun _ _ u _ => Finset.mem_univ u)
      let Nv : Finset V := insert v (H.neighborFinset v)
      have hNv_card : Nv.card ≤ 2 := by
        have hv_not : v ∉ H.neighborFinset v := fun hv =>
          H.loopless.irrefl v ((H.mem_neighborFinset v v).mp hv)
        rw [Finset.card_insert_of_notMem hv_not, H.card_neighborFinset_eq_degree]
        omega
      let Rset : Set V := {u : V | u ≠ v ∧ ¬ H.Adj v u}
      let _ : DecidablePred (· ∈ Rset) := Classical.decPred _
      let Rf : Finset V := Finset.univ.filter (· ∈ Rset)
      have hdisj : Disjoint Nv Rf := by
        rw [Finset.disjoint_left]
        intro u huN huR
        rw [Finset.mem_filter] at huR
        simp only [Nv, Finset.mem_insert, mem_neighborFinset] at huN
        rcases huN with rfl | hadj
        · exact huR.2.1 rfl
        · exact huR.2.2 hadj
      have hun : Nv ∪ Rf = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Nv, Rf, Finset.mem_insert, mem_neighborFinset,
          Finset.mem_filter, Finset.mem_univ, true_and, Rset, Set.mem_ofPred_eq]
        constructor
        · intro _; trivial
        · intro _
          by_cases huv : u = v
          · left; left; exact huv
          · by_cases hadj : H.Adj v u
            · left; right; exact hadj
            · right; exact ⟨huv, hadj⟩
      have hR_card : Fintype.card {x : V // x ∈ Rset} = Rf.card := by
        simp [Rf, Fintype.card_subtype]
      have hcard_eq : Nv.card + Fintype.card {x : V // x ∈ Rset} = n := by
        rw [hR_card, ← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, hn]
      have hlt : Fintype.card {x : V // x ∈ Rset} < n := by
        have hpos : 0 < Nv.card := Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v _⟩
        omega
      let H' := H.induce Rset
      have hH'_deg : ∀ u, H'.degree u ≤ 2 := fun u => le_trans (degree_induce_le H Rset u) (hdeg_le u.1)
      have hH'_no_reg : ∀ S' : Finset {x : V // x ∈ Rset}, S'.Nonempty →
          (∀ x ∈ S', ∀ y, H'.Adj x y → y ∈ S') → ∃ x ∈ S', H'.degree x ≤ 1 := by
        intro S' hS'ne hclosed
        let S : Finset V := S'.image Subtype.val
        have hSne : S.Nonempty := hS'ne.image Subtype.val
        by_cases hH_closed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S
        · obtain ⟨x, hxS, hx1⟩ := hno_reg S hSne hH_closed
          rcases Finset.mem_image.mp hxS with ⟨x', hx'S, rfl⟩
          exact ⟨x', hx'S, le_trans (degree_induce_le H Rset x') hx1⟩
        · push Not at hH_closed
          rcases hH_closed with ⟨x, hxS, y, hxy, hyS⟩
          rcases Finset.mem_image.mp hxS with ⟨⟨x, hxR⟩, hx'S, rfl⟩
          by_cases hyR : y ∈ Rset
          · have hadj' : H'.Adj ⟨x, hxR⟩ ⟨y, hyR⟩ := hxy
            have hyS' := hclosed ⟨x, hxR⟩ hx'S ⟨y, hyR⟩ hadj'
            exact (hyS (Finset.mem_image_of_mem Subtype.val hyS')).elim
          · refine ⟨⟨x, hxR⟩, hx'S, ?_⟩
            have himg_sub : (H'.neighborFinset ⟨x, hxR⟩).image Subtype.val ⊆
                (H.neighborFinset x).erase y := by
              intro z hz
              rcases Finset.mem_image.mp hz with ⟨⟨w, hw⟩, hwx, rfl⟩
              exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact hyR hw,
                (H.mem_neighborFinset x w).mpr ((H'.mem_neighborFinset ⟨x, hxR⟩ ⟨w, hw⟩).mp hwx)⟩
            have hc := Finset.card_le_card himg_sub
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              H'.card_neighborFinset_eq_degree,
              Finset.card_erase_of_mem ((H.mem_neighborFinset x y).mpr hxy),
              H.card_neighborFinset_eq_degree] at hc
            have := hdeg_le x
            omega
      have hIH := ih (Fintype.card {x : V // x ∈ Rset}) hlt {x : V // x ∈ Rset} H' rfl hH'_deg hH'_no_reg
      have hIndep := one_add_indepNum_induce_le H v
      change 1 + H'.indepNum ≤ H.indepNum at hIndep
      omega

theorem annihilationNumber_le_indepNum_of_connected_maxDegree_two
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : G.maxDegree = 2) :
    G.annihilationNumber ≤ G.indepNum := by
  have : Nonempty V := hConn.nonempty
  let n := Fintype.card V
  have hcard_ge : 2 ≤ n := by
    have := G.maxDegree_lt_card_verts
    dsimp [n]
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by dsimp [n] at hcard_ge; omega)
  let degs := degreeMultiset G
  let cand := (Finset.Iic degs).filter (fun S => Multiset.sum S ≤ G.edgeFinset.card)
  have hcand_ne : cand.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Multiset.zero_le _), by simp⟩⟩
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup cand hcand_ne Multiset.card
  have hS_le : S ≤ degs := Finset.mem_Iic.mp (Finset.mem_filter.mp hS_mem).1
  have hS_sum : S.sum ≤ G.edgeFinset.card := (Finset.mem_filter.mp hS_mem).2
  have ha_eq : G.annihilationNumber = S.card := hS_eq
  have hpos_deg : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hConn v w
    cases p with
    | nil => exact (hw rfl).elim
    | cons hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  have hdeg_le2 : ∀ v : V, G.degree v ≤ 2 := fun v => by
    have := G.degree_le_maxDegree v
    omega
  let V1 : Finset V := Finset.univ.filter (fun v => G.degree v = 1)
  let V2 : Finset V := Finset.univ.filter (fun v => G.degree v = 2)
  have hdisj12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [V1, V2, Finset.mem_filter] at hv1 hv2
    omega
  have hun12 : V1 ∪ V2 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, V1, V2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 := hpos_deg v
    have h2 := hdeg_le2 v
    omega
  have hn_eq : V1.card + V2.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj12, hun12, Finset.card_univ]
  have hsum_deg : ∑ v : V, G.degree v = 2 * n - V1.card := by
    have hsplit : ∑ v : V, G.degree v = (∑ v ∈ V1, G.degree v) + (∑ v ∈ V2, G.degree v) := by
      rw [← Finset.sum_union hdisj12, hun12]
    have hs1 : ∑ v ∈ V1, G.degree v = V1.card := by
      calc ∑ v ∈ V1, G.degree v = ∑ _v ∈ V1, 1 := Finset.sum_congr rfl fun v hv =>
              (Finset.mem_filter.mp hv).2
        _ = V1.card := by simp
    have hs2 : ∑ v ∈ V2, G.degree v = 2 * V2.card := by
      calc ∑ v ∈ V2, G.degree v = ∑ _v ∈ V2, 2 := Finset.sum_congr rfl fun v hv =>
              (Finset.mem_filter.mp hv).2
        _ = 2 * V2.card := by simp [Nat.mul_comm]
    rw [hsplit, hs1, hs2]
    omega
  have h2m_eq : 2 * G.edgeFinset.card = 2 * n - V1.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G, hsum_deg]
  have htree : n ≤ G.edgeFinset.card + 1 := card_le_edgeFinset_card_add_one G hConn
  have hV1_le : V1.card ≤ 2 := by omega
  have hones_degs : degs.count 1 = V1.card := by
    unfold degs degreeMultiset V1
    rw [multiset_count_eq_filter_card]
    rfl
  have hall_S : ∀ x ∈ S, x = 1 ∨ x = 2 := by
    intro x hx
    have hx' : x ∈ degs := Multiset.subset_of_le hS_le hx
    simp only [degs, degreeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and] at hx'
    rcases hx' with ⟨v, rfl⟩
    have h1 := hpos_deg v
    have h2 := hdeg_le2 v
    omega
  have hS_split : S.count 1 + S.count 2 = S.card := by
    have : ∀ M : Multiset ℕ, (∀ x ∈ M, x = 1 ∨ x = 2) → M.count 1 + M.count 2 = M.card := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp
      | cons a m ih =>
        have ha := hM a (by simp)
        have hm := ih fun x hx => hM x (by simp [hx])
        rcases ha with rfl | rfl <;> simp [Multiset.count_cons_self, Multiset.count_cons_of_ne] <;> omega
    exact this S hall_S
  have hS_sum_eq : S.sum = S.count 1 + 2 * S.count 2 := by
    have : ∀ M : Multiset ℕ, (∀ x ∈ M, x = 1 ∨ x = 2) → M.sum = M.count 1 + 2 * M.count 2 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp
      | cons a m ih =>
        have ha := hM a (by simp)
        have hm := ih fun x hx => hM x (by simp [hx])
        rcases ha with rfl | rfl <;> simp [Multiset.count_cons_self, Multiset.count_cons_of_ne] <;> omega
    exact this S hall_S
  have hS_count1_le : S.count 1 ≤ V1.card := by
    rw [← hones_degs]
    exact Multiset.count_le_of_le 1 hS_le
  have h2S_card : 2 * S.card ≤ G.edgeFinset.card + V1.card := by
    have : 2 * S.card = S.sum + S.count 1 := by omega
    omega
  rw [ha_eq]
  by_cases hV1_zero : V1.card = 0
  · have hm_eq : G.edgeFinset.card = n := by omega
    have ha_bound : 2 * S.card ≤ n := by omega
    obtain ⟨v₀⟩ := hConn.nonempty
    let Nv : Finset V := insert v₀ (G.neighborFinset v₀)
    have hv₀_deg : G.degree v₀ = 2 := by
      have hv1 : v₀ ∉ V1 := fun h => by
        have := Finset.card_pos.mpr ⟨v₀, h⟩
        omega
      simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and] at hv1
      have h1 := hpos_deg v₀; have h2 := hdeg_le2 v₀; omega
    have hNv_card : Nv.card = 3 := by
      have hv_not : v₀ ∉ G.neighborFinset v₀ := fun hv =>
        G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp hv)
      rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree, hv₀_deg]
    let Rset : Set V := {u : V | u ≠ v₀ ∧ ¬ G.Adj v₀ u}
    let _ : DecidablePred (· ∈ Rset) := Classical.decPred _
    let Rf : Finset V := Finset.univ.filter (· ∈ Rset)
    have hdisj : Disjoint Nv Rf := by
      rw [Finset.disjoint_left]
      intro u huN huR
      rw [Finset.mem_filter] at huR
      simp only [Nv, Finset.mem_insert, mem_neighborFinset] at huN
      rcases huN with rfl | hadj
      · exact huR.2.1 rfl
      · exact huR.2.2 hadj
    have hun : Nv ∪ Rf = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Nv, Rf, Finset.mem_insert, mem_neighborFinset,
        Finset.mem_filter, Finset.mem_univ, true_and, Rset, Set.mem_ofPred_eq]
      constructor
      · intro _; trivial
      · intro _
        by_cases huv : u = v₀
        · left; left; exact huv
        · by_cases hadj : G.Adj v₀ u
          · left; right; exact hadj
          · right; exact ⟨huv, hadj⟩
    have hR_card : Fintype.card {x : V // x ∈ Rset} + 3 = n := by
      have hc : Fintype.card {x : V // x ∈ Rset} = Rf.card := by simp [Rf, Fintype.card_subtype]
      rw [hc, ← hNv_card, Nat.add_comm, ← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
    let H' := G.induce Rset
    have hH'_deg : ∀ u, H'.degree u ≤ 2 := fun u => le_trans (degree_induce_le G Rset u) (hdeg_le2 u.1)
    have hH'_no_reg : ∀ S' : Finset {x : V // x ∈ Rset}, S'.Nonempty →
        (∀ x ∈ S', ∀ y, H'.Adj x y → y ∈ S') → ∃ x ∈ S', H'.degree x ≤ 1 := by
      intro S' hS'ne hclosed
      let Sc : Finset V := S'.image Subtype.val
      have hSc_ne : Sc.Nonempty := hS'ne.image Subtype.val
      have hSc_sub_R : ∀ x ∈ Sc, x ∈ Rset := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨a, ha⟩, _, rfl⟩; exact ha
      have hv₀_not_Sc : v₀ ∉ Sc := fun hv => (hSc_sub_R v₀ hv).1 rfl
      obtain ⟨x₀, hx₀⟩ := hSc_ne
      obtain ⟨p⟩ := hConn x₀ v₀
      obtain ⟨x, hxSc, y, hySc, hxy⟩ := walk_exit_edge p Sc hx₀ hv₀_not_Sc
      rcases Finset.mem_image.mp hxSc with ⟨⟨x, hxR⟩, hx'S, rfl⟩
      by_cases hyR : y ∈ Rset
      · have hyS' := hclosed ⟨x, hxR⟩ hx'S ⟨y, hyR⟩ hxy
        exact (hySc (Finset.mem_image_of_mem Subtype.val hyS')).elim
      · refine ⟨⟨x, hxR⟩, hx'S, ?_⟩
        have himg_sub : (H'.neighborFinset ⟨x, hxR⟩).image Subtype.val ⊆
            (G.neighborFinset x).erase y := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨⟨w, hw⟩, hwx, rfl⟩
          exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact hyR hw,
            (G.mem_neighborFinset x w).mpr ((H'.mem_neighborFinset ⟨x, hxR⟩ ⟨w, hw⟩).mp hwx)⟩
        have hc := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          H'.card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
          G.card_neighborFinset_eq_degree] at hc
        have := hdeg_le2 x
        omega
    have hrem := two_mul_indepNum_of_le_two_not_regular (Fintype.card {x : V // x ∈ Rset})
      {x : V // x ∈ Rset} H' rfl hH'_deg hH'_no_reg
    have hIndep := one_add_indepNum_induce_le G v₀
    change 1 + H'.indepNum ≤ G.indepNum at hIndep
    omega
  · have hV1_even : Even V1.card := ⟨n - G.edgeFinset.card, by omega⟩
    have hV1_two : V1.card = 2 := by
      rcases hV1_even with ⟨k, hk⟩
      omega
    have hm_eq : G.edgeFinset.card = n - 1 := by omega
    have ha_bound : 2 * S.card ≤ n + 1 := by omega
    have hno_reg : ∀ Sc : Finset V, Sc.Nonempty → (∀ v ∈ Sc, ∀ u, G.Adj v u → u ∈ Sc) →
        ∃ v ∈ Sc, G.degree v ≤ 1 := by
      intro Sc hSc_ne hclosed
      by_cases hfull : Sc = Finset.univ
      · subst hfull
        have hne_V1 : V1.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne_V1
        exact ⟨v, Finset.mem_univ v, by rw [(Finset.mem_filter.mp hv).2]⟩
      · have hex_not : (Finset.univ \ Sc).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro he
          apply hfull
          ext x
          constructor
          · intro _; exact Finset.mem_univ x
          · intro hx
            by_contra hxS
            have : x ∈ Finset.univ \ Sc := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
            rw [he] at this
            exact Finset.notMem_empty x this
        obtain ⟨x₀, hx₀⟩ := hSc_ne
        obtain ⟨w₀, hw₀⟩ := hex_not
        obtain ⟨p⟩ := hConn x₀ w₀
        obtain ⟨x, hxSc, y, hySc, hxy⟩ := walk_exit_edge p Sc hx₀ (Finset.mem_sdiff.mp hw₀).2
        exact (hySc (hclosed x hxSc y hxy)).elim
    have h2alpha := two_mul_indepNum_of_le_two_not_regular n V G rfl hdeg_le2 hno_reg
    omega

end TxGraffiti1.GuptaBound
