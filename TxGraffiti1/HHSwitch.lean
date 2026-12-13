module

public import TxGraffiti1.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Havel–Hakimi degree-sequence switching and dominance

This module establishes:
1. `SortedDesc`, `ValidHH`, `dom`, and elementary `(i, j)`-transfer steps `ElemStep`,
   together with factorization of `dom a b` into a finite chain of `ElemStep`s.
2. The 2-switch lemma `exists_maxDeg_neighbors_top` and `validHH_degList`,
   showing every graph's sorted descending degree sequence satisfies `ValidHH`.
3. `dom_degList_induce_havelHakimiStep`: for a maximum-degree vertex `v`,
   `dom (degList (G.induce {u | u ≠ v})) (havelHakimiStep (degList G))`.
-/

namespace TxGraffiti1.HHSwitch

open SimpleGraph

/-- Descending sorted predicate for lists of naturals. -/
def SortedDesc (s : List ℕ) : Prop := s.Pairwise (· ≥ ·)

/-- Non-increasing degree sequence of `G`. -/
noncomputable def degList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)

lemma sortedDesc_degList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SortedDesc (degList G) :=
  Multiset.pairwise_sort _ _

lemma sortedDesc_mergeSort (l : List ℕ) : SortedDesc (l.mergeSort (· ≥ ·)) :=
  List.pairwise_mergeSort' (· ≥ ·) l

lemma sortedDesc_havelHakimiStep (s : List ℕ) :
    SortedDesc (havelHakimiStep s) := by
  cases s with
  | nil => simp [havelHakimiStep, SortedDesc]
  | cons d rest =>
    simp only [havelHakimiStep]
    exact sortedDesc_mergeSort _

lemma sortedDesc_tail {a : ℕ} {l : List ℕ} (h : SortedDesc (a :: l)) : SortedDesc l :=
  (List.pairwise_cons.mp h).2

lemma sortedDesc_head_ge {a : ℕ} {l : List ℕ} (h : SortedDesc (a :: l)) {x : ℕ}
    (hx : x ∈ l) : x ≤ a :=
  (List.pairwise_cons.mp h).1 x hx

lemma sortedDesc_antitone {l : List ℕ} (h : SortedDesc l) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[j] ≤ l[i] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp h i j (lt_trans hlt hj) hj hlt

lemma sortedDesc_getD_antitone {l : List ℕ} (h : SortedDesc l) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l.getD j 0 ≤ l.getD i 0 := by
  have hi : i < l.length := lt_of_le_of_lt hij hj
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] using sortedDesc_antitone h hij hj

lemma sortedDesc_perm_eq {a b : List ℕ} (ha : SortedDesc a) (hb : SortedDesc b)
    (hperm : a.Perm b) : a = b :=
  hperm.eq_of_pairwise' ha hb

lemma getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma degList_length {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degList G).length = Fintype.card V := by
  simp [degList]

lemma degList_perm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degList G : Multiset ℕ) = Finset.univ.val.map fun v => G.degree v :=
  Multiset.sort_eq _ _

lemma degList_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : ∀ u, H.degree u = G.degree u) :
    degList H = degList G := by
  unfold degList
  congr 1
  ext1 u
  simp [hdeg]

/-- Valid non-saturating Havel–Hakimi degree list predicate (by length). -/
def ValidHH : List ℕ → Prop
  | [] => True
  | 0 :: rest => SortedDesc (0 :: rest)
  | (d + 1) :: rest =>
      SortedDesc ((d + 1) :: rest) ∧ d + 1 ≤ rest.length ∧
      (∀ x ∈ rest.take (d + 1), 1 ≤ x) ∧ ValidHH (havelHakimiStep ((d + 1) :: rest))
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

lemma validHH_sortedDesc {l : List ℕ} (h : ValidHH l) : SortedDesc l := by
  cases l with
  | nil => simp [SortedDesc]
  | cons d rest =>
    cases d with
    | zero => simpa [ValidHH] using h
    | succ d' =>
      rw [ValidHH] at h
      exact h.1

lemma havelHakimiStep_sum_of_valid {d : ℕ} {rest : List ℕ}
    (hle : d ≤ rest.length) (hpos : ∀ x ∈ rest.take d, 1 ≤ x) :
    (havelHakimiStep (d :: rest)).sum + d = rest.sum := by
  unfold havelHakimiStep
  dsimp only
  rw [List.splitAt_eq, (List.mergeSort_perm _ _).sum_eq, List.sum_append]
  have hsplit : rest = rest.take d ++ rest.drop d := (List.take_append_drop d rest).symm
  have htake_len : (rest.take d).length = d := List.length_take_of_le hle
  have hmap : ((rest.take d).map (· - 1)).sum + d = (rest.take d).sum := by
    have : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → (l.map (· - 1)).sum + l.length = l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha : 1 ≤ a := hl a (by simp)
        have hl' : ∀ x ∈ l, 1 ≤ x := fun x hx => hl x (by simp [hx])
        rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons]
        have := ih hl'
        omega
    have := this (rest.take d) hpos
    rwa [htake_len] at this
  have hdrop : (rest.take d).sum + (rest.drop d).sum = rest.sum := by
    conv_rhs => rw [hsplit]
    rw [List.sum_append]
  linarith

/-! ### Part 1: Dominance order and elementary `(i, j)`-steps -/

/-- Dominance order on equal-length, equal-sum lists: all prefix sums of `b` are ≤ those of `a`. -/
def dom (a b : List ℕ) : Prop :=
  a.length = b.length ∧ a.sum = b.sum ∧ ∀ k, (b.take k).sum ≤ (a.take k).sum

lemma dom_refl (a : List ℕ) : dom a a :=
  ⟨rfl, rfl, fun _ => le_rfl⟩

lemma dom_trans {a b c : List ℕ} (hab : dom a b) (hbc : dom b c) : dom a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, fun k => (hbc.2.2 k).trans (hab.2.2 k)⟩

lemma prefix_sum_take_succ (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
    List.sum_singleton]

lemma sum_take_eq_sum_range (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    (l.take k).sum = ∑ r ∈ Finset.range k, l.getD r 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefix_sum_take_succ l k hk, ih (Nat.le_of_lt hk), Finset.sum_range_succ,
      getD_eq_getElem hk]

lemma sum_eq_sum_range (l : List ℕ) :
    l.sum = ∑ r ∈ Finset.range l.length, l.getD r 0 := by
  simpa using sum_take_eq_sum_range l l.length le_rfl

/-- One elementary transfer `(i, j)` on sorted descending list `a`:
`i < j < a.length`, `a[i] ≥ a[j] + 2`, `i` is maximal in its value block,
`j` is minimal in its value block, and `b = (a.set i (a[i] - 1)).set j (a[j] + 1)`. -/
def ElemStep (a b : List ℕ) : Prop :=
  ∃ i j : ℕ, ∃ (hi : i < a.length) (hj : j < a.length),
    i < j ∧ a[j] + 2 ≤ a[i] ∧
    (∀ i' (hi' : i' < a.length), i < i' → a[i'] < a[i]) ∧
    (∀ j' (hj' : j' < j), a[j] < a[j']'(lt_trans hj' hj)) ∧
    b = (a.set i (a[i] - 1)).set j (a[j] + 1)

private lemma getElem_set_pair (a : List ℕ) (i j x y k : ℕ) (hij : i ≠ j)
    (hi : i < a.length) (hj : j < a.length) (hk : k < a.length) :
    ((a.set i x).set j y)[k]'(by simp [hk]) =
      if k = j then y else if k = i then x else a[k] := by
  by_cases hkj : k = j
  · subst k; simp only [ite_true]; simp [hj]
  · rw [if_neg hkj, List.getElem_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst k; simp only [ite_true]; simp [hi]
    · rw [if_neg hki, List.getElem_set_ne (Ne.symm hki)]

private lemma take_sum_set_pair (a : List ℕ) (i j : ℕ) (hi : i < a.length)
    (hj : j < a.length) (hij : i < j) (ha_pos : 1 ≤ a[i]) :
    ∀ k ≤ a.length,
      (((a.set i (a[i] - 1)).set j (a[j] + 1)).take k).sum =
      (a.take k).sum + (if j < k then 1 else 0) - (if i < k then 1 else 0) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkl : k < a.length := hk
    have hk_le : k ≤ a.length := Nat.le_of_lt hkl
    have ihk := ih hk_le
    have htake_sum : i < k → 1 ≤ (a.take k).sum := by
      intro hik
      have h1 : (a.take k)[i]'(by simp [hik, hk_le]) = a[i] := List.getElem_take
      have h2 : a[i] ≤ (a.take k).sum := by
        rw [← h1]
        exact List.le_sum_of_mem (List.getElem_mem _)
      omega
    rw [prefix_sum_take_succ _ k (by simp [hkl]), prefix_sum_take_succ a k hkl,
      getElem_set_pair a i j (a[i] - 1) (a[j] + 1) k (ne_of_lt hij) hi hj hkl, ihk]
    by_cases hkj : k = j
    · subst k
      have hik : i < j := hij
      have hik' : i < j + 1 := Nat.lt_succ_of_lt hik
      have h1 : 1 ≤ (a.take j).sum := htake_sum hik
      simp [hij.ne', hik, hik']
      omega
    · rw [if_neg hkj]
      by_cases hki : k = i
      · subst k
        have hjk : ¬ j < i := by omega
        have hjk' : ¬ j < i + 1 := by omega
        simp [hjk, hjk']
        omega
      · rw [if_neg hki]
        have hiff_j : j < k + 1 ↔ j < k := ⟨fun h => by omega, fun h => by omega⟩
        have hiff_i : i < k + 1 ↔ i < k := ⟨fun h => by omega, fun h => by omega⟩
        simp only [hiff_j, hiff_i]
        by_cases h1 : i < k
        · have hge := htake_sum h1
          by_cases h2 : j < k <;> simp [h1, h2] <;> omega
        · have h2 : ¬ j < k := fun h => h1 (lt_trans hij h)
          simp [h1, h2]

lemma elemStep_sortedDesc {a b : List ℕ} (ha : SortedDesc a) (hs : ElemStep a b) :
    SortedDesc b := by
  rcases hs with ⟨i, j, hi, hj, hij, hgap, hi_max, hj_min, rfl⟩
  rw [SortedDesc, List.pairwise_iff_getElem]
  intro p q hp hq hpq
  have hlen : ((a.set i (a[i] - 1)).set j (a[j] + 1)).length = a.length := by simp
  have hp' : p < a.length := hlen ▸ hp
  have hq' : q < a.length := hlen ▸ hq
  rw [getElem_set_pair a i j (a[i] - 1) (a[j] + 1) p (ne_of_lt hij) hi hj hp',
      getElem_set_pair a i j (a[i] - 1) (a[j] + 1) q (ne_of_lt hij) hi hj hq']
  have hapq : a[q]'hq' ≤ a[p]'hp' := sortedDesc_antitone ha (Nat.le_of_lt hpq) hq'
  by_cases hpj : p = j
  · have hqj : q ≠ j := ne_of_gt (hpj ▸ hpq)
    have hqi : q ≠ i := fun h => Nat.not_lt_of_gt (hpj ▸ hpq) (h ▸ hij)
    rw [if_pos hpj, if_neg hqj, if_neg hqi]
    have hq_le_j : a[q]'hq' ≤ a[j]'hj := by
      have : a[q]'hq' ≤ a[p]'hp' := hapq
      simpa [hpj] using this
    omega
  · rw [if_neg hpj]
    by_cases hqj : q = j
    · rw [if_pos hqj]
      by_cases hpi : p = i
      · rw [if_pos hpi]; omega
      · rw [if_neg hpi]
        have hlt : a[j]'hj < a[p]'hp' :=
          hj_min p (Nat.lt_of_le_of_ne (Nat.le_of_lt (hqj ▸ hpq)) hpj)
        omega
    · rw [if_neg hqj]
      by_cases hpi : p = i
      · rw [if_pos hpi, if_neg (ne_of_gt (hpi ▸ hpq))]
        have hlt : a[q]'hq' < a[i]'hi := hi_max q hq' (hpi ▸ hpq)
        omega
      · rw [if_neg hpi]
        by_cases hqi : q = i
        · rw [if_pos hqi]
          have h_le : a[i]'hi ≤ a[p]'hp' := by simpa [hqi] using hapq
          omega
        · rw [if_neg hqi]; exact hapq

lemma elemStep_dom {a b : List ℕ} (hs : ElemStep a b) : dom a b := by
  rcases hs with ⟨i, j, hi, hj, hij, hgap, _, _, rfl⟩
  have ha_pos : 1 ≤ a[i] := by omega
  have hlen : ((a.set i (a[i] - 1)).set j (a[j] + 1)).length = a.length := by simp
  have hpref := take_sum_set_pair a i j hi hj hij ha_pos
  have hsum_eq : ((a.set i (a[i] - 1)).set j (a[j] + 1)).sum = a.sum := by
    have h1 := hpref a.length le_rfl
    have ha_all : (a.take a.length).sum = a.sum := by simp
    have hb_all : (((a.set i (a[i] - 1)).set j (a[j] + 1)).take a.length).sum =
        ((a.set i (a[i] - 1)).set j (a[j] + 1)).sum := by simp [List.take_of_length_le]
    rw [ha_all, hb_all, if_pos hj, if_pos hi] at h1
    have h2 : 1 ≤ a.sum := by
      have : a[i] ≤ a.sum := List.le_sum_of_mem (List.getElem_mem hi)
      omega
    omega
  refine ⟨hlen.symm, hsum_eq.symm, fun k => ?_⟩
  by_cases hk : k ≤ a.length
  · rw [hpref k hk]
    by_cases hij_k : j < k
    · have hik : i < k := lt_trans hij hij_k
      rw [if_pos hij_k, if_pos hik]
      have h1 : 1 ≤ (a.take k).sum := by
        have hget : (a.take k)[i]'(by simp [hik, hk]) = a[i] := List.getElem_take
        have : a[i] ≤ (a.take k).sum := hget ▸ List.le_sum_of_mem (List.getElem_mem _)
        omega
      omega
    · rw [if_neg hij_k]
      by_cases hik : i < k
      · rw [if_pos hik]; omega
      · rw [if_neg hik]; omega
  · have hk' : a.length ≤ k := Nat.le_of_not_ge hk
    rw [List.take_of_length_le (by simp [hk']), List.take_of_length_le hk', hsum_eq]

lemma dom_of_elemStep_dom_bound {a b s : List ℕ} (hs : ElemStep a s)
    (hab : dom a b) (i j : ℕ) (hi : i < a.length) (hj : j < a.length) (hij : i < j)
    (ha_pos : 1 ≤ a[i])
    (hs_eq : s = (a.set i (a[i] - 1)).set j (a[j] + 1))
    (hstrict : ∀ k, i < k → k ≤ j → (b.take k).sum < (a.take k).sum) :
    dom s b := by
  subst hs_eq
  have hlen : ((a.set i (a[i] - 1)).set j (a[j] + 1)).length = a.length := by simp
  have hpref := take_sum_set_pair a i j hi hj hij ha_pos
  have hsum_eq := (elemStep_dom hs).2.1
  refine ⟨by rw [hlen, hab.1], hsum_eq.symm.trans hab.2.1, fun k => ?_⟩
  by_cases hk : k ≤ a.length
  · rw [hpref k hk]
    have hdomk := hab.2.2 k
    by_cases hik : i < k
    · by_cases hjk : j < k
      · rw [if_pos hjk, if_pos hik]
        have h1 : 1 ≤ (a.take k).sum := by
          have hget : (a.take k)[i]'(by simp [hik, hk]) = a[i] := List.getElem_take
          have : a[i] ≤ (a.take k).sum := hget ▸ List.le_sum_of_mem (List.getElem_mem _)
          omega
        omega
      · rw [if_neg hjk, if_pos hik]
        have hlt := hstrict k hik (Nat.le_of_not_gt hjk)
        omega
    · have hjk : ¬ j < k := fun h => hik (lt_trans hij h)
      rw [if_neg hjk, if_neg hik]
      omega
  · have hk' : a.length ≤ k := Nat.le_of_not_ge hk
    have hk1 : ((a.set i (a[i] - 1)).set j (a[j] + 1)).length ≤ k := by simp [hk']
    have hk2 : b.length ≤ k := by rw [← hab.1]; exact hk'
    rw [List.take_of_length_le hk1, List.take_of_length_le hk2, ← hsum_eq, hab.2.1]

/-- Any `dom a b` between descending sorted lists factors into a finite `ElemStep` chain. -/
theorem elemStep_induction_on_dom {P : List ℕ → List ℕ → Prop}
    (hrefl : ∀ a, P a a)
    (hstep : ∀ a s b, SortedDesc a → SortedDesc b → ElemStep a s → dom s b → P s b → P a b)
    {a b : List ℕ} (ha : SortedDesc a) (hb : SortedDesc b) (hab : dom a b) : P a b := by
  classical
  let pot : List ℕ → ℕ := fun x =>
    ∑ k ∈ Finset.range x.length, ((x.take (k + 1)).sum - (b.take (k + 1)).sum)
  have hind : ∀ m : ℕ, ∀ a : List ℕ,
      SortedDesc a → dom a b → pot a = m → P a b := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a ha hab hm
      by_cases heq : a = b
      · subst heq; exact hrefl _
      · have hlen : a.length = b.length := hab.1
        have hex_diff : ∃ p < a.length, a.getD p 0 ≠ b.getD p 0 := by
          by_contra hnone
          push Not at hnone
          apply heq
          refine List.ext_getElem hlen fun p hp1 hp2 => ?_
          exact (getD_eq_getElem hp1).symm.trans ((hnone p hp1).trans (getD_eq_getElem hp2))
        let diffs := (Finset.range a.length).filter (fun p => a.getD p 0 ≠ b.getD p 0)
        have hdiffs_ne : diffs.Nonempty := by
          rcases hex_diff with ⟨p, hp, hne⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hne⟩⟩
        let p := diffs.min' hdiffs_ne
        have hp_mem : p ∈ diffs := Finset.min'_mem diffs hdiffs_ne
        have hp_lt : p < a.length := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
        have hp_ne : a.getD p 0 ≠ b.getD p 0 := (Finset.mem_filter.mp hp_mem).2
        have hbefore : ∀ r < p, a.getD r 0 = b.getD r 0 := by
          intro r hrp
          by_contra hrne
          have hr_mem : r ∈ diffs :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hrp hp_lt), hrne⟩
          exact Nat.not_le_of_gt hrp (Finset.min'_le diffs r hr_mem)
        have hpref_eq : (a.take p).sum = (b.take p).sum := by
          rw [sum_take_eq_sum_range a p (le_of_lt hp_lt),
            sum_take_eq_sum_range b p (by rw [← hlen]; exact le_of_lt hp_lt)]
          refine Finset.sum_congr rfl fun r hr => ?_
          exact hbefore r (Finset.mem_range.mp hr)
        have hp_gt : b.getD p 0 < a.getD p 0 := by
          have hdomp := hab.2.2 (p + 1)
          rw [prefix_sum_take_succ a p hp_lt,
            prefix_sum_take_succ b p (by rw [← hlen]; exact hp_lt),
            ← getD_eq_getElem hp_lt, ← getD_eq_getElem (by rw [← hlen]; exact hp_lt),
            hpref_eq] at hdomp
          omega
        -- Pick i = max { k < a.length | a.getD k 0 = a.getD p 0 }
        let eqp := (Finset.range a.length).filter (fun k => a.getD k 0 = a.getD p 0)
        have heqp_ne : eqp.Nonempty :=
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, rfl⟩⟩
        let i := eqp.max' heqp_ne
        have hi_mem : i ∈ eqp := Finset.max'_mem eqp heqp_ne
        have hi_lt : i < a.length := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
        have hi_eq : a.getD i 0 = a.getD p 0 := (Finset.mem_filter.mp hi_mem).2
        have hpi : p ≤ i := Finset.le_max' eqp p
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, rfl⟩)
        have hi_max : ∀ i' (hi' : i' < a.length), i < i' → a[i']'hi' < a[i]'hi_lt := by
          intro i' hi' hii'
          have hle := sortedDesc_antitone ha (le_of_lt hii') hi'
          have hne : a.getD i' 0 ≠ a.getD p 0 := by
            intro heq'
            have hmem : i' ∈ eqp := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', heq'⟩
            exact Nat.not_le_of_gt hii' (Finset.le_max' eqp i' hmem)
          rw [getD_eq_getElem hi', ← hi_eq, getD_eq_getElem hi_lt] at hne
          omega
        -- Find first q > p with a.getD q 0 < b.getD q 0
        let lt_set := (Finset.range a.length).filter (fun k => p < k ∧ a.getD k 0 < b.getD k 0)
        have hlt_ne : lt_set.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : ∀ k ∈ Finset.range a.length, b.getD k 0 ≤ a.getD k 0 := by
            intro k hk
            have hk_lt := Finset.mem_range.mp hk
            by_cases hkp : k < p
            · exact le_of_eq (hbefore k hkp).symm
            · by_cases hkp2 : k = p
              · subst hkp2; exact le_of_lt hp_gt
              · by_contra hlt
                push Not at hlt
                have hk_mem : k ∈ lt_set :=
                  Finset.mem_filter.mpr ⟨hk, ⟨by omega, hlt⟩⟩
                rw [hempty] at hk_mem
                exact Finset.notMem_empty k hk_mem
          have hsum_gt : b.sum < a.sum := by
            rw [sum_eq_sum_range a, sum_eq_sum_range b, ← hlen]
            exact Finset.sum_lt_sum hall ⟨p, Finset.mem_range.mpr hp_lt, hp_gt⟩
          exact ne_of_lt hsum_gt hab.2.1.symm
        let q := lt_set.min' hlt_ne
        have hq_mem : q ∈ lt_set := Finset.min'_mem lt_set hlt_ne
        have hq_lt : q < a.length := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
        have hpq : p < q := (Finset.mem_filter.mp hq_mem).2.1
        have hq_val : a.getD q 0 < b.getD q 0 := (Finset.mem_filter.mp hq_mem).2.2
        have hq_ge : ∀ r, p ≤ r → r < q → b.getD r 0 ≤ a.getD r 0 := by
          intro r hpr hrq
          by_cases heqr : r = p
          · subst heqr; exact le_of_lt hp_gt
          · by_contra hlt
            push Not at hlt
            have hr_mem : r ∈ lt_set := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_trans hrq hq_lt), ⟨by omega, hlt⟩⟩
            exact Nat.not_le_of_gt hrq (Finset.min'_le lt_set r hr_mem)
        have hiq : i < q := by
          by_contra hqi
          have hqi' : q ≤ i := Nat.le_of_not_gt hqi
          have ha_iq := sortedDesc_getD_antitone ha hqi' hi_lt
          have hb_qp := sortedDesc_getD_antitone hb (le_of_lt hpq) (by rw [← hlen]; exact hq_lt)
          rw [hi_eq] at ha_iq
          omega
        -- Pick j = min { k < a.length | a.getD k 0 = a.getD q 0 }
        let eqq := (Finset.range a.length).filter (fun k => a.getD k 0 = a.getD q 0)
        have heqq_ne : eqq.Nonempty :=
          ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, rfl⟩⟩
        let j := eqq.min' heqq_ne
        have hj_mem : j ∈ eqq := Finset.min'_mem eqq heqq_ne
        have hj_lt : j < a.length := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
        have hj_eq : a.getD j 0 = a.getD q 0 := (Finset.mem_filter.mp hj_mem).2
        have hjq : j ≤ q := Finset.min'_le eqq q
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, rfl⟩)
        have hij : i < j := by
          by_contra hji
          have hle := sortedDesc_getD_antitone ha (Nat.le_of_not_gt hji) hi_lt
          have hbq_le_bp : b.getD q 0 ≤ b.getD p 0 :=
            sortedDesc_getD_antitone hb (le_of_lt hpq) (by rw [← hlen]; exact hq_lt)
          omega
        have hgap : a[j] + 2 ≤ a[i] := by
          have hbq_le_bp : b.getD q 0 ≤ b.getD p 0 :=
            sortedDesc_getD_antitone hb (le_of_lt hpq) (by rw [← hlen]; exact hq_lt)
          rw [← getD_eq_getElem hi_lt, ← getD_eq_getElem hj_lt, hi_eq, hj_eq]
          omega
        have hj_min : ∀ j' (hj'j : j' < j), a[j]'hj_lt < a[j']'(lt_trans hj'j hj_lt) := by
          intro j' hj'j
          have hj'_lt : j' < a.length := lt_trans hj'j hj_lt
          have hle := sortedDesc_antitone ha (le_of_lt hj'j) hj_lt
          have hne : a.getD j' 0 ≠ a.getD q 0 := by
            intro heq'
            have hmem : j' ∈ eqq :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'_lt, heq'⟩
            exact Nat.not_le_of_gt hj'j (Finset.min'_le eqq j' hmem)
          rw [getD_eq_getElem hj'_lt, ← hj_eq, getD_eq_getElem hj_lt] at hne
          omega
        let s := (a.set i (a[i] - 1)).set j (a[j] + 1)
        have hs_step : ElemStep a s := ⟨i, j, hi_lt, hj_lt, hij, hgap, hi_max, hj_min, rfl⟩
        have hs_sorted : SortedDesc s := elemStep_sortedDesc ha hs_step
        have hstrict : ∀ k, i < k → k ≤ j → (b.take k).sum < (a.take k).sum := by
          intro k hik hkj
          have hk_lt : k ≤ a.length := le_trans hkj (le_of_lt hj_lt)
          rw [sum_take_eq_sum_range a k hk_lt,
            sum_take_eq_sum_range b k (by rw [← hlen]; exact hk_lt)]
          refine Finset.sum_lt_sum ?_ ⟨p, Finset.mem_range.mpr (by omega), hp_gt⟩
          intro r hr
          have hr_lt := Finset.mem_range.mp hr
          by_cases hrp : r < p
          · exact le_of_eq (hbefore r hrp).symm
          · exact hq_ge r (by omega) (lt_of_lt_of_le hr_lt (le_trans hkj hjq))
        have hsb : dom s b :=
          dom_of_elemStep_dom_bound hs_step hab i j hi_lt hj_lt hij (by omega) rfl hstrict
        have hpot_lt : pot s < pot a := by
          have hs_len : s.length = a.length := by simp [s]
          have hpref := take_sum_set_pair a i j hi_lt hj_lt hij (by omega)
          have hterm_le : ∀ k ∈ Finset.range a.length,
              ((s.take (k + 1)).sum - (b.take (k + 1)).sum) ≤
              ((a.take (k + 1)).sum - (b.take (k + 1)).sum) := by
            intro k hk
            have hk_le : k + 1 ≤ a.length := Finset.mem_range.mp hk
            have hs_eq : (s.take (k + 1)).sum =
                (a.take (k + 1)).sum + (if j < k + 1 then 1 else 0) -
                  (if i < k + 1 then 1 else 0) := hpref (k + 1) hk_le
            rw [hs_eq]
            by_cases hik : i < k + 1
            · by_cases hjk : j < k + 1
              · rw [if_pos hjk, if_pos hik]
                have h1 : 1 ≤ (a.take (k + 1)).sum := by
                  have hget : (a.take (k + 1))[i]'(by simp [hik, hk_le]) = a[i] := List.getElem_take
                  have : a[i] ≤ (a.take (k + 1)).sum := hget ▸ List.le_sum_of_mem (List.getElem_mem _)
                  omega
                omega
              · rw [if_neg hjk, if_pos hik]; omega
            · have hjk : ¬ j < k + 1 := fun h => hik (lt_trans hij h)
              rw [if_neg hjk, if_neg hik]; omega
          have hi_in : i ∈ Finset.range a.length := Finset.mem_range.mpr hi_lt
          have hterm_lt : ((s.take (i + 1)).sum - (b.take (i + 1)).sum) <
              ((a.take (i + 1)).sum - (b.take (i + 1)).sum) := by
            have hs_eq : (s.take (i + 1)).sum =
                (a.take (i + 1)).sum + (if j < i + 1 then 1 else 0) -
                  (if i < i + 1 then 1 else 0) := hpref (i + 1) hi_lt
            rw [hs_eq, if_neg (by omega), if_pos (Nat.lt_succ_self i)]
            have h1 : (b.take (i + 1)).sum < (a.take (i + 1)).sum := by
              rw [sum_take_eq_sum_range a (i + 1) hi_lt,
                sum_take_eq_sum_range b (i + 1) (by rw [← hlen]; exact hi_lt)]
              refine Finset.sum_lt_sum ?_ ⟨p, Finset.mem_range.mpr (by omega), hp_gt⟩
              intro r hr
              have hr_lt := Finset.mem_range.mp hr
              by_cases hrp : r < p
              · exact le_of_eq (hbefore r hrp).symm
              · exact hq_ge r (by omega) (lt_of_lt_of_le hr_lt (by omega))
            omega
          simp only [pot, hs_len]
          exact Finset.sum_lt_sum hterm_le ⟨i, hi_in, hterm_lt⟩
        have hPsb : P s b := ih (pot s) (hm ▸ hpot_lt) s hs_sorted hsb rfl
        exact hstep a s b ha hb hs_step hsb hPsb
  exact hind (pot a) a ha hab rfl

/-! ### Part 2: Vertex-switching lemma and Havel–Hakimi validity -/

private lemma sym2_ne {V : Type*} {a b c d : V} (hac : a ≠ c) (had : a ≠ d) :
    (s(a, b) : Sym2 V) ≠ s(c, d) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · exact hac h1
  · exact had h1

private lemma sym2_ne_right {V : Type*} {a b c d : V} (hbc : b ≠ c) (hbd : b ≠ d) :
    (s(a, b) : Sym2 V) ≠ s(c, d) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨_, h2⟩ | ⟨_, h2⟩)
  · exact hbd h2
  · exact hbc h2

private lemma finset_val_union_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) : (A ∪ B).val = A.val + B.val := by
  ext x
  rw [Multiset.count_add]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
  · exact ((Finset.disjoint_left.mp hdisj) hA hB).elim
  · have hAB : x ∈ A ∪ B := Finset.mem_union_left B hA
    rw [Multiset.count_eq_one_of_mem (A ∪ B).nodup hAB,
      Multiset.count_eq_one_of_mem A.nodup hA, Multiset.count_eq_zero.mpr hB]
  · have hAB : x ∈ A ∪ B := Finset.mem_union_right A hB
    rw [Multiset.count_eq_one_of_mem (A ∪ B).nodup hAB,
      Multiset.count_eq_zero.mpr hA, Multiset.count_eq_one_of_mem B.nodup hB]
  · have hAB : x ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim hA hB
    rw [Multiset.count_eq_zero.mpr hAB, Multiset.count_eq_zero.mpr hA, Multiset.count_eq_zero.mpr hB]

private lemma finset_val_partition_of_subset {α : Type*} [DecidableEq α] {A U : Finset α}
    (h : A ⊆ U) : U.val = A.val + (U \ A).val := by
  have hun : A ∪ (U \ A) = U := Finset.union_sdiff_of_subset h
  conv_lhs => rw [← hun]
  exact finset_val_union_of_disjoint disjoint_sdiff_self_right

/-- Toggle `{v, x}`, `{y, w}` (removed) and `{v, y}`, `{x, w}` (added) without changing vertex degrees. -/
private def switchAdj {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (v x y w : V) (hvy : v ≠ y) (hxw : x ≠ w) : SimpleGraph V where
  Adj a b :=
    if (s(a, b) : Sym2 V) = s(v, x) ∨ (s(a, b) : Sym2 V) = s(y, w) then False
    else if (s(a, b) : Sym2 V) = s(v, y) ∨ (s(a, b) : Sym2 V) = s(x, w) then True
    else H.Adj a b
  symm := ⟨fun {a b} h => by
    have hsw : (s(b, a) : Sym2 V) = s(a, b) := Sym2.eq_swap
    simpa only [hsw, H.adj_comm] using h⟩
  loopless := ⟨fun a h => by
    change (if (s(a, a) : Sym2 V) = s(v, x) ∨ (s(a, a) : Sym2 V) = s(y, w) then False
      else if (s(a, a) : Sym2 V) = s(v, y) ∨ (s(a, a) : Sym2 V) = s(x, w) then True
      else H.Adj a a) at h
    by_cases h1 : (s(a, a) : Sym2 V) = s(v, x) ∨ (s(a, a) : Sym2 V) = s(y, w)
    · rw [if_pos h1] at h; exact h
    · rw [if_neg h1] at h
      by_cases h2 : (s(a, a) : Sym2 V) = s(v, y) ∨ (s(a, a) : Sym2 V) = s(x, w)
      · rcases h2 with h2 | h2
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact hvy (h2a.symm.trans h2b)
          · exact hvy (h2b.symm.trans h2a)
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact hxw (h2a.symm.trans h2b)
          · exact hxw (h2b.symm.trans h2a)
      · rw [if_neg h2] at h
        exact H.loopless.irrefl a h⟩

private instance switchAdjDecidable {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v x y w : V) (hvy : v ≠ y) (hxw : x ≠ w) :
    DecidableRel (switchAdj H v x y w hvy hxw).Adj := by
  intro a b
  unfold switchAdj
  dsimp only
  infer_instance

private lemma switchAdj_adj_iff {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (v x y w : V) (hvy : v ≠ y) (hxw : x ≠ w) (a b : V) :
    (switchAdj H v x y w hvy hxw).Adj a b ↔
      if (s(a, b) : Sym2 V) = s(v, x) ∨ (s(a, b) : Sym2 V) = s(y, w) then False
      else if (s(a, b) : Sym2 V) = s(v, y) ∨ (s(a, b) : Sym2 V) = s(x, w) then True
      else H.Adj a b := Iff.rfl

private lemma switchAdj_card_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {v x y w : V} (hvx : H.Adj v x) (hyw : H.Adj y w)
    (hnvy : ¬ H.Adj v y) (hnxw : ¬ H.Adj x w)
    (hvy : v ≠ y) (hxw : x ≠ w) (hxy : x ≠ y) (hvw : v ≠ w) :
    (∀ u, (switchAdj H v x y w hvy hxw).degree u = H.degree u) ∧
    (switchAdj H v x y w hvy hxw).neighborFinset v =
      insert y ((H.neighborFinset v).erase x) := by
  classical
  let H' := switchAdj H v x y w hvy hxw
  have hnv : v ≠ x := H.ne_of_adj hvx
  have hnyw : y ≠ w := H.ne_of_adj hyw
  have hnv_eq : H'.neighborFinset v = insert y ((H.neighborFinset v).erase x) := by
    ext u
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
    dsimp only [H']
    rw [switchAdj_adj_iff]
    have hneq_yw : s(v, u) ≠ s(y, w) := sym2_ne hvy hvw
    have hneq_xw : s(v, u) ≠ s(x, w) := sym2_ne hnv hvw
    simp only [hneq_yw, hneq_xw, or_false]
    by_cases hux : u = x
    · subst u
      simp [Sym2.eq_iff, hnv, hnv.symm, hxy, hxy.symm, hvx, hvy, hvw]
    · by_cases huy : u = y
      · subst u
        simp [Sym2.eq_iff, hxy, hxy.symm, hvy, hvy.symm, hvw, hnv, hnvy]
      · simp [Sym2.eq_iff, hux, huy, hnv, hnv.symm, hvy, hvy.symm]
  have hdeg : ∀ u, H'.degree u = H.degree u := by
    intro u
    rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    by_cases huv : u = v
    · subst u
      rw [hnv_eq]
      have hx_mem : x ∈ H.neighborFinset v := (H.mem_neighborFinset v x).mpr hvx
      have hy_not : y ∉ (H.neighborFinset v).erase x := fun hy =>
        hnvy ((H.mem_neighborFinset v y).mp (Finset.mem_erase.mp hy).2)
      rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx_mem]
      have hpos : 0 < (H.neighborFinset v).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
      omega
    · by_cases hux : u = x
      · subst u
        have heq : H'.neighborFinset x = insert w ((H.neighborFinset x).erase v) := by
          ext z
          rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
          dsimp only [H']
          rw [switchAdj_adj_iff]
          have hneq_yw : s(x, z) ≠ s(y, w) := sym2_ne hxy hxw
          have hneq_vy : s(x, z) ≠ s(v, y) := sym2_ne hnv.symm hxy
          simp only [hneq_yw, hneq_vy, false_or, or_false]
          by_cases hzv : z = v
          · subst z
            simp [Sym2.eq_iff, hnv, hnv.symm, hvw, hvw.symm, hxw, hvx.symm]
          · by_cases hzw : z = w
            · subst z
              simp [Sym2.eq_iff, hvw, hvw.symm, hxw, hxw.symm, hnv, hnxw]
            · simp [Sym2.eq_iff, hzv, hzw, hnv, hnv.symm, hxw, hxw.symm]
        rw [heq]
        have hv_mem : v ∈ H.neighborFinset x := (H.mem_neighborFinset x v).mpr hvx.symm
        have hw_not : w ∉ (H.neighborFinset x).erase v := fun hw =>
          hnxw ((H.mem_neighborFinset x w).mp (Finset.mem_erase.mp hw).2)
        rw [Finset.card_insert_of_notMem hw_not, Finset.card_erase_of_mem hv_mem]
        have hpos : 0 < (H.neighborFinset x).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
        omega
      · by_cases huy : u = y
        · subst u
          have heq : H'.neighborFinset y = insert v ((H.neighborFinset y).erase w) := by
            ext z
            rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
            dsimp only [H']
            rw [switchAdj_adj_iff]
            have hneq_vx : s(y, z) ≠ s(v, x) := sym2_ne hvy.symm hxy.symm
            have hneq_xw : s(y, z) ≠ s(x, w) := sym2_ne hxy.symm hnyw
            simp only [hneq_vx, hneq_xw, false_or, or_false]
            by_cases hzw : z = w
            · subst z
              simp [Sym2.eq_iff, hvw, hvw.symm, hnyw, hnyw.symm, hvy, hyw]
            · by_cases hzv : z = v
              · subst z
                simp [Sym2.eq_iff, hvw, hvw.symm, hnyw, hvy, hvy.symm, hnvy]
              · simp [Sym2.eq_iff, hzw, hzv, hnyw, hnyw.symm, hvy, hvy.symm]
          rw [heq]
          have hw_mem : w ∈ H.neighborFinset y := (H.mem_neighborFinset y w).mpr hyw
          have hv_not : v ∉ (H.neighborFinset y).erase w := fun hv =>
            hnvy ((H.mem_neighborFinset y v).mp (Finset.mem_erase.mp hv).2).symm
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hw_mem]
          have hpos : 0 < (H.neighborFinset y).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
          omega
        · by_cases huw : u = w
          · subst u
            have heq : H'.neighborFinset w = insert x ((H.neighborFinset w).erase y) := by
              ext z
              rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
              dsimp only [H']
              rw [switchAdj_adj_iff]
              have hneq_vx : s(w, z) ≠ s(v, x) := sym2_ne hvw.symm hxw.symm
              have hneq_vy : s(w, z) ≠ s(v, y) := sym2_ne hvw.symm hnyw.symm
              simp only [hneq_vx, hneq_vy, false_or, or_false]
              have hnwx : ¬ H.Adj w x := fun h => hnxw h.symm
              by_cases hzy : z = y
              · subst z
                simp [Sym2.eq_iff, hxw, hxw.symm, hnyw, hnyw.symm, hxy, hxy.symm, hyw.symm]
              · by_cases hzx : z = x
                · subst z
                  simp [Sym2.eq_iff, hxy, hxy.symm, hnyw, hnyw.symm, hxw, hxw.symm, hnwx]
                · simp [Sym2.eq_iff, hzy, hzx, hnyw, hnyw.symm, hxw, hxw.symm]
            rw [heq]
            have hy_mem : y ∈ H.neighborFinset w := (H.mem_neighborFinset w y).mpr hyw.symm
            have hx_not : x ∉ (H.neighborFinset w).erase y := fun hx =>
              hnxw ((H.mem_neighborFinset w x).mp (Finset.mem_erase.mp hx).2).symm
            rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hy_mem]
            have hpos : 0 < (H.neighborFinset w).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
            omega
          · have heq : H'.neighborFinset u = H.neighborFinset u := by
              ext z
              rw [mem_neighborFinset, mem_neighborFinset]
              dsimp only [H']
              rw [switchAdj_adj_iff]
              have h1 : s(u, z) ≠ s(v, x) := sym2_ne huv hux
              have h2 : s(u, z) ≠ s(y, w) := sym2_ne huy huw
              have h3 : s(u, z) ≠ s(v, y) := sym2_ne huv huy
              have h4 : s(u, z) ≠ s(x, w) := sym2_ne hux huw
              simp [h1, h2, h3, h4]
            rw [heq]
  exact ⟨hdeg, hnv_eq⟩

/-- **2-Switch Lemma**: Given any graph `G` and vertex `v`, there exists a graph `H`
with identical vertex degrees whose `v`-neighbors all have degrees ≥ those of non-neighbors of `v`. -/
theorem exists_maxDeg_neighbors_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
      (∀ u, H.degree u = G.degree u) ∧
      (∀ x ∈ H.neighborFinset v, ∀ y ∉ H.neighborFinset v, y ≠ v → G.degree y ≤ G.degree x) := by
  classical
  let cap := G.degree v * (Fintype.card V + 1) + 1
  let deficit : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], ℕ := fun H =>
    cap - ∑ u ∈ H.neighborFinset v, G.degree u
  have hind : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ u, H.degree u = G.degree u) → deficit H = m →
      ∃ H' : SimpleGraph V, ∃ _ : DecidableRel H'.Adj,
        (∀ u, H'.degree u = G.degree u) ∧
        (∀ x ∈ H'.neighborFinset v, ∀ y ∉ H'.neighborFinset v, y ≠ v → G.degree y ≤ G.degree x) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H _ hdeg hm
      by_cases hgood : ∀ x ∈ H.neighborFinset v, ∀ y ∉ H.neighborFinset v, y ≠ v →
          G.degree y ≤ G.degree x
      · exact ⟨H, inferInstance, hdeg, hgood⟩
      · push Not at hgood
        rcases hgood with ⟨x, hx, y, hy, hyv, hxy_deg⟩
        have hvx : H.Adj v x := (H.mem_neighborFinset v x).mp hx
        have hnvy : ¬ H.Adj v y := fun h => hy ((H.mem_neighborFinset v y).mpr h)
        have hnv : v ≠ x := H.ne_of_adj hvx
        have hxy : x ≠ y := fun h => by subst h; exact hy hx
        have hdeg_xy : H.degree x < H.degree y := by rw [hdeg x, hdeg y]; exact hxy_deg
        -- Find w ∈ N_H(y) \ insert x (N_H(x) \ {v})
        let bad := insert x ((H.neighborFinset x).erase v)
        have hbad_card : bad.card ≤ H.degree x := by
          have hv_mem : v ∈ H.neighborFinset x := (H.mem_neighborFinset x v).mpr hvx.symm
          have h1 : ((H.neighborFinset x).erase v).card = H.degree x - 1 := by
            rw [Finset.card_erase_of_mem hv_mem, H.card_neighborFinset_eq_degree]
          have h2 : bad.card ≤ ((H.neighborFinset x).erase v).card + 1 := Finset.card_insert_le _ _
          have hpos : 0 < H.degree x := by
            rw [← H.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, hv_mem⟩
          omega
        have hdiff_ne : ((H.neighborFinset y) \ bad).Nonempty := by
          rw [← Finset.card_pos]
          have hsub_u : H.neighborFinset y ⊆ (H.neighborFinset y \ bad) ∪ bad := fun u hu => by
            rw [Finset.mem_union, Finset.mem_sdiff]
            by_cases hb : u ∈ bad <;> simp [hu, hb]
          have hle := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          rw [H.card_neighborFinset_eq_degree] at hle
          omega
        obtain ⟨w, hw⟩ := hdiff_ne
        rw [Finset.mem_sdiff, mem_neighborFinset] at hw
        rcases hw with ⟨hyw, hw_not_bad⟩
        have hwx : w ≠ x := fun h => hw_not_bad (by simp [bad, h])
        have hnxw : ¬ H.Adj x w := by
          intro hadj
          by_cases hwv : w = v
          · subst hwv; exact hnvy hyw.symm
          · exact hw_not_bad (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨hwv, (H.mem_neighborFinset x w).mpr hadj⟩))
        have hvw : v ≠ w := fun h => by subst h; exact hnvy hyw.symm
        obtain ⟨hdeg', hnv'⟩ := switchAdj_card_neighborFinset H hvx hyw hnvy hnxw hyv.symm hwx.symm hxy hvw
        let H' := switchAdj H v x y w hyv.symm hwx.symm
        have hdeg'_G : ∀ u, H'.degree u = G.degree u := fun u => (hdeg' u).trans (hdeg u)
        have hsum_le_cap : ∑ u ∈ H'.neighborFinset v, G.degree u < cap := by
          have hbound : ∑ u ∈ H'.neighborFinset v, G.degree u ≤
              ∑ _u ∈ H'.neighborFinset v, Fintype.card V :=
            Finset.sum_le_sum fun u _ => by
              have := G.degree_lt_card_verts u
              omega
          have hcard_eq : (H'.neighborFinset v).card = G.degree v := by
            rw [H'.card_neighborFinset_eq_degree, hdeg'_G v]
          rw [Finset.sum_const, nsmul_eq_mul, hcard_eq] at hbound
          dsimp [cap]
          nlinarith
        have hsum_gt : ∑ u ∈ H.neighborFinset v, G.degree u <
            ∑ u ∈ H'.neighborFinset v, G.degree u := by
          rw [hnv']
          have hy_not : y ∉ (H.neighborFinset v).erase x := fun h =>
            hy (Finset.mem_erase.mp h).2
          rw [Finset.sum_insert hy_not,
            ← Finset.add_sum_erase (H.neighborFinset v) (fun u => G.degree u) hx]
          omega
        have hdef_lt : deficit H' < deficit H := by
          dsimp [deficit]
          omega
        exact ih (deficit H') (hm ▸ hdef_lt) H' hdeg'_G rfl
  exact hind (deficit G) G (fun _ => rfl) rfl

lemma sort_split_partition_of_top {A B : Multiset ℕ} {d : ℕ}
    (hlen : A.card = d) (htop : ∀ x ∈ A, ∀ y ∈ B, y ≤ x) :
    ((A + B).sort (· ≥ ·)).take d = A.sort (· ≥ ·) ∧
    ((A + B).sort (· ≥ ·)).drop d = B.sort (· ≥ ·) := by
  let L := (A + B).sort (· ≥ ·)
  let SA := A.sort (· ≥ ·)
  let SB := B.sort (· ≥ ·)
  have hSA_len : SA.length = d := by
    have : (SA : Multiset ℕ) = A := Multiset.sort_eq _ _
    have := congrArg Multiset.card this
    simpa [hlen] using this
  have hperm : L.Perm (SA ++ SB) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
    have hL : (L : Multiset ℕ) = A + B := Multiset.sort_eq _ _
    have hA : (SA : Multiset ℕ) = A := Multiset.sort_eq _ _
    have hB : (SB : Multiset ℕ) = B := Multiset.sort_eq _ _
    rw [hL, hA, hB]
  have hsorted : SortedDesc (SA ++ SB) := by
    rw [SortedDesc, List.pairwise_append]
    refine ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩
    intro x hx y hy
    have hxA : x ∈ A := by
      have : x ∈ (SA : Multiset ℕ) := hx
      rwa [Multiset.sort_eq] at this
    have hyB : y ∈ B := by
      have : y ∈ (SB : Multiset ℕ) := hy
      rwa [Multiset.sort_eq] at this
    exact htop x hxA y hyB
  have heq : L = SA ++ SB := sortedDesc_perm_eq (Multiset.pairwise_sort _ _) hsorted hperm
  change L.take d = SA ∧ L.drop d = SB
  rw [heq]
  exact ⟨by simp [hSA_len], by simp [hSA_len]⟩

/-- Removing `v` from `G` gives degrees `G.degree u - 1` on `N_G(v)` and `G.degree u` elsewhere. -/
lemma degList_induce_erase_perm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [DecidablePred (· ∈ ({u : V | u ≠ v} : Set V))] :
    (degList (G.induce ({u : V | u ≠ v} : Set V)) : Multiset ℕ) =
      (G.neighborFinset v).val.map (fun u => G.degree u - 1) +
      ((Finset.univ.erase v \ G.neighborFinset v).val.map fun u => G.degree u) := by
  let S : Set V := {u | u ≠ v}
  rw [degList_perm]
  have hdeg_in : ∀ u : {x : V // x ∈ S}, (G.induce S).degree u =
      if G.Adj v u.1 then G.degree u.1 - 1 else G.degree u.1 := by
    intro u
    rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have himg : ((G.induce S).neighborFinset u).image Subtype.val =
        (G.neighborFinset u.1).erase v := by
      ext z
      simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset, Subtype.exists]
      constructor
      · rintro ⟨w, hw, hwz, rfl⟩
        exact ⟨hw, hwz⟩
      · rintro ⟨hzv, huz⟩
        exact ⟨z, hzv, huz, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    by_cases hadj : G.Adj v u.1
    · have hv_mem : v ∈ G.neighborFinset u.1 := (G.mem_neighborFinset u.1 v).mpr hadj.symm
      rw [if_pos hadj, Finset.card_erase_of_mem hv_mem]
    · have hv_not : v ∉ G.neighborFinset u.1 := fun hv =>
        hadj ((G.mem_neighborFinset u.1 v).mp hv).symm
      rw [if_neg hadj, Finset.erase_eq_self.mpr hv_not]
  have hmap_sub : Finset.univ.val.map (fun u : {x : V // x ∈ S} => (G.induce S).degree u) =
      (Finset.univ.erase v).val.map (fun u => if G.Adj v u then G.degree u - 1 else G.degree u) := by
    have hinj : Function.Injective (Subtype.val : {x : V // x ∈ S} → V) := Subtype.val_injective
    have himg : Finset.univ.image (Subtype.val : {x : V // x ∈ S} → V) = Finset.univ.erase v := by
      ext x; simp [S]
    rw [← himg, Finset.image_val_of_injOn (fun a _ b _ h => hinj h), Multiset.map_map]
    refine Multiset.map_congr rfl fun u _ => ?_
    exact hdeg_in u
  rw [hmap_sub]
  have hpart : (Finset.univ.erase v).val =
      (G.neighborFinset v).val + (Finset.univ.erase v \ G.neighborFinset v).val := by
    refine finset_val_partition_of_subset fun x hx => ?_
    rw [mem_neighborFinset] at hx
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hx).symm, Finset.mem_univ x⟩
  rw [hpart, Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl fun u hu => ?_
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    exact if_pos hadj
  · refine Multiset.map_congr rfl fun u hu => ?_
    rw [Finset.mem_val, Finset.mem_sdiff, mem_neighborFinset] at hu
    exact if_neg hu.2

private lemma degList_cons_of_maxDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv : ∀ u, G.degree u ≤ G.degree v) :
    degList G = G.degree v :: ((Finset.univ.erase v).val.map fun u => G.degree u).sort (· ≥ ·) := by
  let rest := ((Finset.univ.erase v).val.map fun u => G.degree u).sort (· ≥ ·)
  have hperm : (degList G).Perm (G.degree v :: rest) := by
    rw [← Multiset.coe_eq_coe]
    change (degList G : Multiset ℕ) = G.degree v ::ₘ (rest : Multiset ℕ)
    rw [degList_perm]
    have hrest : (rest : Multiset ℕ) = (Finset.univ.erase v).val.map fun u => G.degree u :=
      Multiset.sort_eq _ _
    rw [hrest]
    have hv_mem : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
    conv_lhs =>
      rw [← Finset.insert_erase hv_mem,
        Finset.insert_val_of_notMem (Finset.notMem_erase v Finset.univ), Multiset.map_cons]
  have hsorted : SortedDesc (G.degree v :: rest) := by
    rw [SortedDesc, List.pairwise_cons]
    refine ⟨fun x hx => ?_, Multiset.pairwise_sort _ _⟩
    have hx' : x ∈ (rest : Multiset ℕ) := hx
    rw [Multiset.sort_eq] at hx'
    rw [Multiset.mem_map] at hx'
    rcases hx' with ⟨u, _, rfl⟩
    exact hv u
  exact sortedDesc_perm_eq (sortedDesc_degList G) hsorted hperm

private lemma validHH_degList_aux : ∀ n : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → ValidHH (degList G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hn
    by_cases hEmpty : IsEmpty V
    · have hempty : degList G = [] := by
        rw [← List.length_eq_zero_iff, degList_length]
        exact Fintype.card_eq_zero_iff.mpr hEmpty
      rw [hempty]
      simp [ValidHH]
    · haveI : Nonempty V := not_isEmpty_iff.mp hEmpty
      obtain ⟨v, hv_eq⟩ := G.exists_maximal_degree_vertex
      have hv : ∀ u, G.degree u ≤ G.degree v := fun u => by
        rw [← hv_eq]; exact G.degree_le_maxDegree u
      cases hd : G.degree v with
      | zero =>
        have hcons := degList_cons_of_maxDeg G v hv
        rw [hd] at hcons
        rw [hcons, ValidHH]
        rw [← hcons]
        exact sortedDesc_degList G
      | succ d' =>
        let d := Nat.succ d'
        obtain ⟨H, instH, hdegH, htop⟩ := exists_maxDeg_neighbors_top G v
        have hvH : ∀ u, H.degree u ≤ H.degree v := fun u => by
          rw [hdegH u, hdegH v]; exact hv u
        have hdegList_eq : degList H = degList G := degList_congr hdegH
        let S : Set V := {u | u ≠ v}
        letI : DecidablePred (· ∈ S) := Classical.decPred _
        have hcard_lt : Fintype.card {x : V // x ∈ S} < n := by
          have hn' : Fintype.card V = n := hn
          have hfin : Fintype.card {x : V // x ∈ S} = (Finset.univ.erase v).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp [S]
          rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega
        have hIH := ih (Fintype.card {x : V // x ∈ S}) hcard_lt {x : V // x ∈ S}
          (H.induce S) rfl
        have hcons := degList_cons_of_maxDeg H v hvH
        have hHdv : H.degree v = d := by rw [hdegH v, hd]
        rw [hHdv] at hcons
        let rest := ((Finset.univ.erase v).val.map fun u => H.degree u).sort (· ≥ ·)
        have hpart : (Finset.univ.erase v).val =
            (H.neighborFinset v).val + (Finset.univ.erase v \ H.neighborFinset v).val :=
          finset_val_partition_of_subset fun x hx =>
            Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset v x).mp hx)).symm, Finset.mem_univ x⟩
        let A := (H.neighborFinset v).val.map fun u => H.degree u
        let B := (Finset.univ.erase v \ H.neighborFinset v).val.map fun u => H.degree u
        have hrest_eq : rest = (A + B).sort (· ≥ ·) := by
          change ((Finset.univ.erase v).val.map fun u => H.degree u).sort (· ≥ ·) = (A + B).sort (· ≥ ·)
          rw [hpart, Multiset.map_add]
        have hA_len : A.card = d := by
          rw [Multiset.card_map, Finset.card_val, H.card_neighborFinset_eq_degree, hHdv]
        have hAB_top : ∀ x ∈ A, ∀ y ∈ B, y ≤ x := by
          intro x hx y hy
          rw [Multiset.mem_map] at hx hy
          rcases hx with ⟨ux, hux, rfl⟩
          rcases hy with ⟨uy, huy, rfl⟩
          rw [Finset.mem_val, Finset.mem_sdiff, Finset.mem_erase] at huy
          rw [hdegH ux, hdegH uy]
          exact htop ux hux uy huy.2 huy.1.1
        obtain ⟨htake, hdrop⟩ := sort_split_partition_of_top hA_len hAB_top
        rw [← hrest_eq] at htake hdrop
        have hHH_eq : havelHakimiStep (d :: rest) = degList (H.induce S) := by
          have hperm : (havelHakimiStep (d :: rest)).Perm (degList (H.induce S)) := by
            rw [← Multiset.coe_eq_coe, degList_induce_erase_perm H v]
            unfold havelHakimiStep
            dsimp only
            rw [List.splitAt_eq]; dsimp only
            rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _),
              ← Multiset.coe_add, ← Multiset.map_coe]
            congr 1
            · rw [htake, Multiset.sort_eq]
              simp only [A, Multiset.map_map, Function.comp_def]
            · rw [hdrop, Multiset.sort_eq]
          exact sortedDesc_perm_eq (sortedDesc_havelHakimiStep _) (sortedDesc_degList _) hperm
        have hlen_d : d ≤ rest.length := by
          have : (rest : Multiset ℕ) = A + B := by
            rw [hrest_eq, Multiset.sort_eq]
          have hrc : rest.length = A.card + B.card := by
            simpa using congrArg Multiset.card this
          omega
        have hpos_take : ∀ x ∈ rest.take d, 1 ≤ x := by
          intro x hx
          rw [htake] at hx
          have hx' : x ∈ A := by
            have : x ∈ (A.sort (· ≥ ·) : Multiset ℕ) := hx
            rwa [Multiset.sort_eq] at this
          rcases Multiset.mem_map.mp hx' with ⟨u, hu, rfl⟩
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr ((H.mem_neighborFinset v u).mp hu).symm⟩
        rw [← hdegList_eq, hcons, ValidHH]
        refine ⟨?_, hlen_d, hpos_take, ?_⟩
        · rw [← hcons]; exact sortedDesc_degList H
        · rw [hHH_eq]; exact hIH

/-- For every finite simple graph `G`, `degList G` satisfies `ValidHH`. -/
theorem validHH_degList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ValidHH (degList G) :=
  validHH_degList_aux (Fintype.card V) V G rfl

private lemma elem_perm_set_pair (l : List ℕ) (i j : ℕ) (hi : i < l.length)
    (hj : j < l.length) (hij : i ≠ j) (x y : ℕ) :
    (((l.set i x).set j y : List ℕ) : Multiset ℕ) + {l[i], l[j]} =
      (l : Multiset ℕ) + {x, y} := by
  have h1 : ∀ (a : List ℕ) (k : ℕ) (hk : k < a.length) (v : ℕ),
      ((a.set k v : List ℕ) : Multiset ℕ) + {a[k]} = (a : Multiset ℕ) + {v} := by
    intro a k hk v
    induction a generalizing k with
    | nil => simp at hk
    | cons hd tl ih =>
      cases k with
      | zero =>
        rw [List.set_cons_zero, List.getElem_cons_zero]
        change ({v} + (tl : Multiset ℕ)) + {hd} = ({hd} + (tl : Multiset ℕ)) + {v}
        ac_rfl
      | succ k' =>
        rw [List.set_cons_succ, List.getElem_cons_succ]
        change ({hd} + ((tl.set k' v : List ℕ) : Multiset ℕ)) + {tl[k']'(by simpa using hk)} =
          ({hd} + (tl : Multiset ℕ)) + {v}
        have hk' : k' < tl.length := by simpa using hk
        have := ih k' hk'
        calc ({hd} + ((tl.set k' v : List ℕ) : Multiset ℕ)) + {tl[k']'hk'}
            = {hd} + (((tl.set k' v : List ℕ) : Multiset ℕ) + {tl[k']'hk'}) := by ac_rfl
          _ = {hd} + ((tl : Multiset ℕ) + {v}) := by rw [this]
          _ = ({hd} + (tl : Multiset ℕ)) + {v} := by ac_rfl
  have hlen1 : (l.set i x).length = l.length := List.length_set
  have hji : (l.set i x)[j]'(hlen1 ▸ hj) = l[j] := by rw [List.getElem_set_ne hij]
  have ha := h1 (l.set i x) j (hlen1 ▸ hj) y
  rw [hji] at ha
  have hb := h1 l i hi x
  calc (((l.set i x).set j y : List ℕ) : Multiset ℕ) + {l[i], l[j]}
      = ((((l.set i x).set j y : List ℕ) : Multiset ℕ) + {l[j]}) + {l[i]} := by
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    _ = (((l.set i x : List ℕ) : Multiset ℕ) + {y}) + {l[i]} := by rw [ha]
    _ = (((l.set i x : List ℕ) : Multiset ℕ) + {l[i]}) + {y} := by ac_rfl
    _ = ((l : Multiset ℕ) + {x}) + {y} := by rw [hb]
    _ = (l : Multiset ℕ) + {x, y} := by
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

lemma dom_transfer_elem (R : Multiset ℕ) {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    dom ((R + {y, x - 1}).sort (· ≥ ·)) ((R + {y - 1, x}).sort (· ≥ ·)) := by
  by_cases heq : x = y
  · subst heq
    have : R + {x, x - 1} = R + {x - 1, x} := by
      congr 1; exact Multiset.pair_comm x (x - 1)
    rw [this]
    exact dom_refl _
  · have hlt : x < y := lt_of_le_of_ne hxy heq
    let A := (R + {y, x - 1}).sort (· ≥ ·)
    let B := (R + {y - 1, x}).sort (· ≥ ·)
    have hA_sorted : SortedDesc A := Multiset.pairwise_sort _ _
    have hy_mem : y ∈ A := by
      have : y ∈ (A : Multiset ℕ) := by rw [Multiset.sort_eq]; simp
      exact this
    have hx_mem : x - 1 ∈ A := by
      have : x - 1 ∈ (A : Multiset ℕ) := by rw [Multiset.sort_eq]; simp
      exact this
    let eq_y := (Finset.range A.length).filter (fun k => A.getD k 0 = y)
    have heqy_ne : eq_y.Nonempty := by
      rcases List.mem_iff_getElem.mp hy_mem with ⟨k, hk, hka⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by rw [getD_eq_getElem hk, hka]⟩⟩
    let i := eq_y.max' heqy_ne
    have hi_mem : i ∈ eq_y := Finset.max'_mem eq_y heqy_ne
    have hi_lt : i < A.length := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
    have hi_eq : A[i] = y := by
      rw [← getD_eq_getElem hi_lt]; exact (Finset.mem_filter.mp hi_mem).2
    have hi_max : ∀ i' (hi' : i' < A.length), i < i' → A[i']'hi' < A[i]'hi_lt := by
      intro i' hi' hii'
      have hle := sortedDesc_antitone hA_sorted (le_of_lt hii') hi'
      have hne : A.getD i' 0 ≠ y := fun h =>
        Nat.not_le_of_gt hii' (Finset.le_max' eq_y i'
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', h⟩))
      rw [getD_eq_getElem hi'] at hne
      omega
    let eq_x := (Finset.range A.length).filter (fun k => A.getD k 0 = x - 1)
    have heqx_ne : eq_x.Nonempty := by
      rcases List.mem_iff_getElem.mp hx_mem with ⟨k, hk, hka⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by rw [getD_eq_getElem hk, hka]⟩⟩
    let j := eq_x.min' heqx_ne
    have hj_mem : j ∈ eq_x := Finset.min'_mem eq_x heqx_ne
    have hj_lt : j < A.length := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_eq : A[j] = x - 1 := by
      rw [← getD_eq_getElem hj_lt]; exact (Finset.mem_filter.mp hj_mem).2
    have hj_min : ∀ j' (hj'j : j' < j), A[j]'hj_lt < A[j']'(lt_trans hj'j hj_lt) := by
      intro j' hj'j
      have hle := sortedDesc_antitone hA_sorted (le_of_lt hj'j) hj_lt
      have hne : A.getD j' 0 ≠ x - 1 := fun h =>
        Nat.not_le_of_gt hj'j (Finset.min'_le eq_x j'
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hj'j hj_lt), h⟩))
      rw [getD_eq_getElem (lt_trans hj'j hj_lt)] at hne
      omega
    have hij : i < j := by
      by_contra hji
      have := sortedDesc_antitone hA_sorted (Nat.le_of_not_gt hji) hi_lt
      omega
    have hgap : A[j] + 2 ≤ A[i] := by omega
    let s := (A.set i (A[i] - 1)).set j (A[j] + 1)
    have hs_step : ElemStep A s := ⟨i, j, hi_lt, hj_lt, hij, hgap, hi_max, hj_min, rfl⟩
    have hs_sorted : SortedDesc s := elemStep_sortedDesc hA_sorted hs_step
    have hs_perm : s.Perm B := by
      rw [← Multiset.coe_eq_coe]
      have h1 := elem_perm_set_pair A i j hi_lt hj_lt (ne_of_lt hij) (A[i] - 1) (A[j] + 1)
      rw [hi_eq, hj_eq] at h1
      have hA_m : (A : Multiset ℕ) = R + {y, x - 1} := Multiset.sort_eq _ _
      have hB_m : (B : Multiset ℕ) = R + {y - 1, x} := Multiset.sort_eq _ _
      rw [hA_m] at h1
      have hxy1 : x - 1 + 1 = x := Nat.sub_add_cancel hx
      rw [hxy1] at h1
      have hcancel : (s : Multiset ℕ) + {y, x - 1} = B + {y, x - 1} := by
        dsimp only [s]
        rw [hi_eq, hj_eq, hxy1, h1, hB_m]
        ac_rfl
      exact add_right_cancel hcancel
    have hs_eq : s = B := sortedDesc_perm_eq hs_sorted (Multiset.pairwise_sort _ _) hs_perm
    change dom A B
    rw [← hs_eq]
    exact elemStep_dom hs_step

/-- Swapping non-top decrements for top decrements gives `dom` (`a ⪰ b`). -/
private lemma dom_swap_decr (M N : Multiset ℕ) (d : ℕ)
    (hN_le : N ≤ M) (hN_card : N.card = d) (hd : d ≤ M.card)
    (hN_pos : ∀ x ∈ N, 1 ≤ x) :
    dom ((M - N + N.map (· - 1)).sort (· ≥ ·))
        (havelHakimiStep (d :: M.sort (· ≥ ·))) := by
  let L := M.sort (· ≥ ·)
  let Ttop : Multiset ℕ := ↑(L.take d)
  have hL_coe : (L : Multiset ℕ) = M := Multiset.sort_eq _ _
  have hL_len : L.length = M.card := by
    simpa using congrArg Multiset.card hL_coe
  have hT_le : Ttop ≤ M := by
    rw [← hL_coe]
    exact Multiset.coe_le.mpr (List.take_sublist d L).subperm
  have hT_card : Ttop.card = d := by
    simp [Ttop, List.length_take_of_le (hL_len ▸ hd)]
  have hsplit : M = Ttop + ↑(L.drop d) := by
    rw [← hL_coe]
    conv_lhs => rw [← List.take_append_drop d L]
    rw [Multiset.coe_add]
  have hM_sub_T : M - Ttop = ↑(L.drop d) := by
    rw [hsplit, add_tsub_cancel_left]
  have hHH_eq : havelHakimiStep (d :: L) = (M - Ttop + Ttop.map (· - 1)).sort (· ≥ ·) := by
    have hperm : (havelHakimiStep (d :: L)).Perm ((M - Ttop + Ttop.map (· - 1)).sort (· ≥ ·)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      unfold havelHakimiStep
      dsimp only
      rw [List.splitAt_eq]; dsimp only
      rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _),
        ← Multiset.coe_add, ← Multiset.map_coe, hM_sub_T, add_comm]
    exact sortedDesc_perm_eq (sortedDesc_havelHakimiStep _) (Multiset.pairwise_sort _ _) hperm
  have hind : ∀ k : ℕ, ∀ N : Multiset ℕ,
      N ≤ M → N.card = d → (∀ x ∈ N, 1 ≤ x) → (N - Ttop).card = k →
      dom ((M - N + N.map (· - 1)).sort (· ≥ ·))
          ((M - Ttop + Ttop.map (· - 1)).sort (· ≥ ·)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro N hN_le' hN_card' hN_pos' hk
      by_cases hNT : N = Ttop
      · subst hNT; exact dom_refl _
      · have hdiff1 : (N - Ttop) ≠ 0 := by
          intro hzero
          have hle : N ≤ Ttop := tsub_eq_zero_iff_le.mp hzero
          have heq := Multiset.eq_of_le_of_card_le hle (by omega)
          exact hNT heq
        have hdiff2 : (Ttop - N) ≠ 0 := by
          intro hzero
          have hle : Ttop ≤ N := tsub_eq_zero_iff_le.mp hzero
          have heq := Multiset.eq_of_le_of_card_le hle (by omega)
          exact hNT heq.symm
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hdiff1
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hdiff2
        have hxN : x ∈ N := Multiset.mem_of_le (Multiset.sub_le_self N Ttop) hx
        have hyT : y ∈ Ttop := Multiset.mem_of_le (Multiset.sub_le_self Ttop N) hy
        have hx_cnt : Multiset.count x Ttop < Multiset.count x N := by
          have := Multiset.count_pos.mpr hx
          rw [Multiset.count_sub] at this
          omega
        have hy_cnt : Multiset.count y N < Multiset.count y Ttop := by
          have := Multiset.count_pos.mpr hy
          rw [Multiset.count_sub] at this
          omega
        have hxy_ne : x ≠ y := fun h => by subst h; omega
        have hx_pos : 1 ≤ x := hN_pos' x hxN
        have hx_drop : x ∈ (L.drop d : Multiset ℕ) := by
          have hcnt_M : Multiset.count x M ≥ Multiset.count x N :=
            Multiset.count_le_of_le x hN_le'
          have hcnt_drop : Multiset.count x ↑(L.drop d) > 0 := by
            have := congrArg (Multiset.count x) hsplit
            rw [Multiset.count_add] at this
            omega
          exact Multiset.count_pos.mp hcnt_drop
        have hxy : x ≤ y := by
          have hx' : x ∈ L.drop d := hx_drop
          have hy' : y ∈ L.take d := hyT
          rcases List.mem_iff_getElem.mp hy' with ⟨py, hpy, rfl⟩
          rcases List.mem_iff_getElem.mp hx' with ⟨px, hpx, rfl⟩
          have hL_s : SortedDesc L := Multiset.pairwise_sort _ _
          have hpy_lt_d : py < d := lt_of_lt_of_le hpy (List.length_take_le d L)
          have hpy_lt_L : py < L.length := lt_of_lt_of_le hpy_lt_d (hL_len ▸ hd)
          have hpx_lt_L : d + px < L.length := by rw [List.length_drop] at hpx; omega
          simp only [List.getElem_take, List.getElem_drop]
          exact sortedDesc_antitone hL_s (by omega) hpx_lt_L
        let N₁ := N.erase x + {y}
        have hN₁_card : N₁.card = d := by
          dsimp only [N₁]
          rw [Multiset.card_add, Multiset.card_erase_of_mem hxN, Multiset.card_singleton, hN_card']
          have hpos : 0 < d := by
            rw [← hN_card']
            exact Multiset.card_pos.mpr (by intro h0; subst h0; simp at hxN)
          exact Nat.sub_add_cancel hpos
        have hcyM : Multiset.count y Ttop ≤ Multiset.count y M := Multiset.count_le_of_le y hT_le
        have hN₁_le : N₁ ≤ M := by
          rw [Multiset.le_iff_count]
          intro z
          have hczM : Multiset.count z N ≤ Multiset.count z M := Multiset.count_le_of_le z hN_le'
          by_cases hzx : z = x <;> by_cases hzy : z = y
          · subst hzx; exact (hxy_ne hzy).elim
          · subst hzx; simp [N₁, hzy, Multiset.count_erase_self]; omega
          · subst hzy; simp [N₁, hzx, Multiset.count_erase_of_ne]; omega
          · simp [N₁, hzx, hzy, Multiset.count_erase_of_ne]; omega
        have hN₁_pos : ∀ z ∈ N₁, 1 ≤ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with hz1 | hz2
          · exact hN_pos' z (Multiset.mem_of_le (Multiset.erase_le _ _) hz1)
          · rw [Multiset.mem_singleton] at hz2; subst hz2; omega
        have hNsub_eq : (N₁ - Ttop) + {x} = N - Ttop := by
          ext z
          rw [Multiset.count_add, Multiset.count_sub, Multiset.count_sub]
          by_cases hzx : z = x <;> by_cases hzy : z = y
          · subst z; exact (hxy_ne hzy).elim
          · subst z
            simp only [N₁, Multiset.count_add, Multiset.count_erase_self,
              Multiset.count_singleton_self, Multiset.count_singleton]
            rw [if_neg hxy_ne]
            omega
          · subst z
            simp only [N₁, Multiset.count_add, Multiset.count_erase_of_ne hxy_ne.symm,
              Multiset.count_singleton_self, Multiset.count_singleton]
            rw [if_neg hxy_ne.symm]
            omega
          · simp only [N₁, Multiset.count_add, Multiset.count_erase_of_ne hzx,
              Multiset.count_singleton]
            rw [if_neg hzy, if_neg hzx]
            omega
        have hlt_k : (N₁ - Ttop).card < k := by
          rw [← hk, ← hNsub_eq, Multiset.card_add, Multiset.card_singleton]
          omega
        have hstep_dom : dom ((M - N + N.map (· - 1)).sort (· ≥ ·))
            ((M - N₁ + N₁.map (· - 1)).sort (· ≥ ·)) := by
          let Rbase := (M - (N + {y})) + (N.erase x).map (· - 1)
          have hMsub1 : M - N = (M - (N + {y})) + {y} := by
            ext z
            rw [Multiset.count_add, Multiset.count_sub, Multiset.count_sub, Multiset.count_add]
            by_cases hzy : z = y
            · subst hzy; simp only [Multiset.count_singleton_self]; omega
            · simp only [Multiset.count_singleton, if_neg hzy]; omega
          have hMsub2 : M - N₁ = (M - (N + {y})) + {x} := by
            ext z
            have hcxM := Multiset.count_le_of_le x hN_le'
            rw [Multiset.count_add, Multiset.count_sub, Multiset.count_sub, Multiset.count_add]
            by_cases hzx : z = x <;> by_cases hzy : z = y
            · subst hzx; exact (hxy_ne hzy).elim
            · subst hzx
              simp only [N₁, Multiset.count_add, Multiset.count_erase_self,
                Multiset.count_singleton_self, Multiset.count_singleton, if_neg hxy_ne]
              omega
            · subst hzy
              simp only [N₁, Multiset.count_add, Multiset.count_erase_of_ne hxy_ne.symm,
                Multiset.count_singleton_self, Multiset.count_singleton, if_neg hxy_ne.symm]
              omega
            · simp only [N₁, Multiset.count_add, Multiset.count_erase_of_ne hzx,
                Multiset.count_singleton, if_neg hzy, if_neg hzx]
              omega
          have hNmap1 : N.map (· - 1) = (N.erase x).map (· - 1) + {x - 1} := by
            conv_lhs => rw [← Multiset.cons_erase hxN]
            rw [Multiset.map_cons, ← Multiset.singleton_add, add_comm]
          have hNmap2 : N₁.map (· - 1) = (N.erase x).map (· - 1) + {y - 1} := by
            simp only [N₁, Multiset.map_add, Multiset.map_singleton]
          have hEq1 : M - N + N.map (· - 1) = Rbase + {y, x - 1} := by
            rw [hMsub1, hNmap1]
            dsimp [Rbase]
            simp only [← Multiset.singleton_add]
            ac_rfl
          have hEq2 : M - N₁ + N₁.map (· - 1) = Rbase + {y - 1, x} := by
            rw [hMsub2, hNmap2]
            dsimp [Rbase]
            simp only [← Multiset.singleton_add]
            ac_rfl
          rw [hEq1, hEq2]
          exact dom_transfer_elem Rbase hx_pos hxy
        exact dom_trans hstep_dom (ih (N₁ - Ttop).card hlt_k N₁ hN₁_le hN₁_card hN₁_pos rfl)
  rw [hHH_eq]
  exact hind (N - Ttop).card N hN_le hN_card hN_pos rfl

theorem dom_degList_induce_havelHakimiStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv : ∀ u, G.degree u ≤ G.degree v) :
    dom (degList (G.induce {u : V | u ≠ v})) (havelHakimiStep (degList G)) := by
  let M := (Finset.univ.erase v).val.map fun u => G.degree u
  let N := (G.neighborFinset v).val.map fun u => G.degree u
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v x).mp hx)).symm, Finset.mem_univ x⟩
  have hpart : (Finset.univ.erase v).val =
      (G.neighborFinset v).val + (Finset.univ.erase v \ G.neighborFinset v).val :=
    finset_val_partition_of_subset hsub
  have hM_eq : M = N + ((Finset.univ.erase v \ G.neighborFinset v).val.map fun u => G.degree u) := by
    show (Finset.univ.erase v).val.map (fun u => G.degree u) =
      (G.neighborFinset v).val.map (fun u => G.degree u) +
      ((Finset.univ.erase v \ G.neighborFinset v).val.map fun u => G.degree u)
    rw [hpart, Multiset.map_add]
  have hM_sub_N : M - N = (Finset.univ.erase v \ G.neighborFinset v).val.map fun u => G.degree u := by
    rw [hM_eq, add_tsub_cancel_left]
  have hN_le : N ≤ M := hM_eq ▸ le_self_add
  have hN_card : N.card = G.degree v := by
    simp [N, G.card_neighborFinset_eq_degree]
  have hd_le : G.degree v ≤ M.card :=
    hN_card ▸ Multiset.card_le_card hN_le
  have hN_pos : ∀ x ∈ N, 1 ≤ x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm⟩
  have hInd_eq : degList (G.induce {u : V | u ≠ v}) = (M - N + N.map (· - 1)).sort (· ≥ ·) := by
    refine sortedDesc_perm_eq (sortedDesc_degList _) (Multiset.pairwise_sort _ _) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, degList_induce_erase_perm G v]
    rw [hM_sub_N, add_comm]
    simp [N, Multiset.map_map, Function.comp_def]
  rw [hInd_eq, degList_cons_of_maxDeg G v hv]
  exact dom_swap_decr M N (G.degree v) hN_le hN_card hd_le hN_pos

end TxGraffiti1.HHSwitch

