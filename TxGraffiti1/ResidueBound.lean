module

public import TxGraffiti1.HHSwitch
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Havel–Hakimi residue bound (`residue G ≤ G.indepNum`)

This module proves:
1. `elimSeq`: the list of eliminated head degrees along a Havel–Hakimi reduction,
   and `residueAux_le_of_dom_elimSeq` showing `dom (elimSeq a) (elimSeq b)` implies
   `residueAux b ≤ residueAux a` for `ValidHH a` and `ValidHH b`.
2. Mutual strong induction on `n = a.length` proving:
   - `dom_elimSeq_of_dom`: `ValidHH a → SortedDesc b → dom a b → ValidHH b ∧ dom (elimSeq a) (elimSeq b)`
   - `dom_elimSeq_of_inv`: `ValidHH a → inv a b → ValidHH b ∧ domPlusOne (elimSeq a) (elimSeq b)`
3. `residue_le_indepNum`: `SimpleGraph.residue G ≤ G.indepNum` for every finite simple graph `G`.
-/

namespace TxGraffiti1.ResidueBound

open SimpleGraph TxGraffiti1.HHSwitch

/-! ### Part 1: Elimination sequence `elimSeq` and `residueAux` comparison -/

/-- Sequence of head degrees eliminated along the Havel–Hakimi process. -/
def elimSeq : List ℕ → List ℕ
  | [] => []
  | d :: rest => d :: elimSeq (havelHakimiStep (d :: rest))
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

private lemma headD_cons (a : ℕ) (l : List ℕ) (d : ℕ) : (a :: l).headD d = a := rfl

private lemma multiset_empty_card : (∅ : Multiset ℕ).card = 0 := rfl

private lemma coe_pair_add (a b : ℕ) : ({a, b} : Multiset ℕ) = {a} + {b} := by
  rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]

private lemma elimSeq_cons (d : ℕ) (rest : List ℕ) :
    elimSeq (d :: rest) = d :: elimSeq (havelHakimiStep (d :: rest)) := by
  rw [elimSeq]

private lemma residueAux_zero_cons (s : List ℕ) :
    residueAux (0 :: s) = 1 + s.length := by
  rw [residueAux]

private lemma residueAux_succ_cons (d : ℕ) (rest : List ℕ) :
    residueAux ((d + 1) :: rest) = residueAux (havelHakimiStep ((d + 1) :: rest)) := by
  rw [residueAux.eq_3]
  exact Nat.succ_ne_zero d

lemma elimSeq_length (l : List ℕ) : (elimSeq l).length = l.length := by
  have hind : ∀ n : ℕ, ∀ x : List ℕ, x.length = n → (elimSeq x).length = x.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      cases x with
      | nil => simp [elimSeq]
      | cons d rest =>
        rw [elimSeq_cons, List.length_cons]
        have hlen : (havelHakimiStep (d :: rest)).length = rest.length :=
          havelHakimiStep_length_cons d rest
        have hlt : (havelHakimiStep (d :: rest)).length < n := by
          rw [hlen, ← hx, List.length_cons]; simp
        rw [ih _ hlt _ rfl, hlen, List.length_cons]
  exact hind l.length l rfl

lemma havelHakimiStep_zero_sorted {rest : List ℕ} (h : SortedDesc (0 :: rest)) :
    ∀ x ∈ rest, x = 0 := by
  intro x hx
  have := sortedDesc_head_ge h hx
  omega

lemma validHH_havelHakimiStep {l : List ℕ} (hl : ValidHH l) :
    ValidHH (havelHakimiStep l) := by
  cases l with
  | nil => simp [havelHakimiStep, ValidHH]
  | cons d rest =>
    cases d with
    | zero =>
      rw [ValidHH] at hl
      have hall0 : ∀ x ∈ rest, x = 0 := havelHakimiStep_zero_sorted hl
      have hstep : ∀ x ∈ havelHakimiStep (0 :: rest), x = 0 := by
        intro x hx
        unfold havelHakimiStep at hx
        dsimp only at hx
        rw [List.splitAt_eq] at hx
        simp only [List.take_zero, List.drop_zero, List.map_nil, List.nil_append,
          List.mem_mergeSort] at hx
        exact hall0 x hx
      cases hs : havelHakimiStep (0 :: rest) with
      | nil => simp [ValidHH]
      | cons hd tl =>
        have hhd : hd = 0 := hstep hd (by rw [hs]; simp)
        subst hhd
        rw [ValidHH, ← hs]
        exact sortedDesc_havelHakimiStep _
    | succ d' =>
      rw [ValidHH] at hl
      exact hl.2.2.2

lemma two_mul_elimSeq_sum_of_valid : ∀ (n : ℕ) (l : List ℕ), l.length = n → ValidHH l →
    2 * (elimSeq l).sum = l.sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hn hl
    cases l with
    | nil => simp [elimSeq]
    | cons d rest =>
      cases d with
      | zero =>
        have hhl := hl
        rw [ValidHH] at hl
        have hall0 : ∀ x ∈ rest, x = 0 := havelHakimiStep_zero_sorted hl
        have hstep0 : ∀ x ∈ havelHakimiStep (0 :: rest), x = 0 := by
          intro x hx
          unfold havelHakimiStep at hx
          dsimp only at hx
          rw [List.splitAt_eq] at hx
          simp only [List.take_zero, List.drop_zero, List.map_nil, List.nil_append,
            List.mem_mergeSort] at hx
          exact hall0 x hx
        have hsum_rest : rest.sum = 0 := List.sum_eq_zero_iff.mpr hall0
        have hsum_step : (havelHakimiStep (0 :: rest)).sum = 0 :=
          List.sum_eq_zero_iff.mpr hstep0
        have hlt : (havelHakimiStep (0 :: rest)).length < n := by
          rw [havelHakimiStep_length_cons, ← hn]; simp
        have hIH := ih _ hlt _ rfl (validHH_havelHakimiStep hhl)
        rw [hsum_step] at hIH
        rw [elimSeq, List.sum_cons, List.sum_cons]
        omega
      | succ d' =>
        have hhl := hl
        rw [ValidHH] at hl
        have hstep_sum := havelHakimiStep_sum_of_valid hl.2.1 hl.2.2.1
        have hlt : (havelHakimiStep ((d' + 1) :: rest)).length < n := by
          rw [havelHakimiStep_length_cons, ← hn]; simp
        have hIH := ih _ hlt _ rfl hl.2.2.2
        rw [elimSeq, List.sum_cons, List.sum_cons]
        omega

lemma residueAux_le_length (l : List ℕ) : residueAux l ≤ l.length := by
  have hind : ∀ n : ℕ, ∀ x : List ℕ, x.length = n → residueAux x ≤ x.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      cases x with
      | nil => simp [residueAux]
      | cons d rest =>
        cases d with
        | zero => rw [residueAux_zero_cons, List.length_cons]; omega
        | succ d' =>
          rw [residueAux_succ_cons]
          have hlen := havelHakimiStep_length_cons (d' + 1) rest
          have hlt : (havelHakimiStep ((d' + 1) :: rest)).length < n := by
            rw [hlen, ← hx, List.length_cons]; simp
          have hIH := ih _ hlt _ rfl
          rw [List.length_cons]
          omega
  exact hind l.length l rfl

lemma elimSeq_take_eq_sum_of_valid : ∀ (n : ℕ) (l : List ℕ), l.length = n → ValidHH l →
    ((elimSeq l).take (l.length - residueAux l)).sum = (elimSeq l).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hn hl
    cases l with
    | nil => simp [elimSeq, residueAux]
    | cons d rest =>
      cases d with
      | zero =>
        have hhl := hl
        rw [residueAux, List.length_cons]
        rw [show (rest.length + 1 - (1 + rest.length)) = 0 by omega, List.take_zero, List.sum_nil]
        rw [ValidHH] at hl
        have hsum_l : (0 :: rest).sum = 0 := by
          simp [List.sum_eq_zero_iff.mpr (havelHakimiStep_zero_sorted hl)]
        have h2 := two_mul_elimSeq_sum_of_valid n (0 :: rest) hn hhl
        omega
      | succ d' =>
        have hhl := hl
        have hle_res := residueAux_le_length (havelHakimiStep ((d' + 1) :: rest))
        have hlen_step := havelHakimiStep_length_cons (d' + 1) rest
        rw [residueAux_succ_cons, elimSeq_cons, List.length_cons]
        have hdiff : rest.length + 1 - residueAux (havelHakimiStep ((d' + 1) :: rest)) =
            ((havelHakimiStep ((d' + 1) :: rest)).length -
              residueAux (havelHakimiStep ((d' + 1) :: rest))) + 1 := by
          omega
        rw [hdiff, List.take_succ_cons, List.sum_cons, List.sum_cons]
        have hlt : (havelHakimiStep ((d' + 1) :: rest)).length < n := by
          rw [hlen_step, ← hn]; simp
        rw [ih _ hlt _ rfl (validHH_havelHakimiStep hhl)]

lemma elimSeq_take_lt_sum_of_valid : ∀ (n : ℕ) (l : List ℕ), l.length = n → ValidHH l →
    ∀ m < l.length - residueAux l, ((elimSeq l).take m).sum < (elimSeq l).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hn hl m hm
    cases l with
    | nil => simp [residueAux] at hm
    | cons d rest =>
      cases d with
      | zero =>
        rw [residueAux, List.length_cons] at hm
        omega
      | succ d' =>
        have hhl := hl
        rw [residueAux_succ_cons, List.length_cons] at hm
        have hlen_step := havelHakimiStep_length_cons (d' + 1) rest
        rw [elimSeq_cons, List.sum_cons]
        cases m with
        | zero =>
          simp only [List.take_zero, List.sum_nil]
          omega
        | succ m' =>
          rw [List.take_succ_cons, List.sum_cons]
          have hlt : (havelHakimiStep ((d' + 1) :: rest)).length < n := by
            rw [hlen_step, ← hn]; simp
          have hm' : m' < (havelHakimiStep ((d' + 1) :: rest)).length -
              residueAux (havelHakimiStep ((d' + 1) :: rest)) := by
            omega
          have hIH := ih _ hlt _ rfl (validHH_havelHakimiStep hhl) m' hm'
          omega

lemma residueAux_le_of_dom_elimSeq {a b : List ℕ} (ha : ValidHH a) (hb : ValidHH b)
    (hdom : dom (elimSeq a) (elimSeq b)) : residueAux b ≤ residueAux a := by
  have hlen : a.length = b.length := by
    have := hdom.1
    rwa [elimSeq_length, elimSeq_length] at this
  let m := b.length - residueAux b
  have hbm : ((elimSeq b).take m).sum = (elimSeq b).sum :=
    elimSeq_take_eq_sum_of_valid b.length b rfl hb
  have hle_sum : ((elimSeq b).take m).sum ≤ ((elimSeq a).take m).sum := hdom.2.2 m
  have htake_a_le : ((elimSeq a).take m).sum ≤ (elimSeq a).sum := by
    conv_rhs => rw [← List.take_append_drop m (elimSeq a)]
    simp only [List.sum_append, Nat.le_add_right]
  have ha_eq : ((elimSeq a).take m).sum = (elimSeq a).sum := by
    have := hdom.2.1
    omega
  have hle_m : a.length - residueAux a ≤ m := by
    by_contra hlt
    push Not at hlt
    have hlt_sum := elimSeq_take_lt_sum_of_valid a.length a rfl ha m hlt
    omega
  dsimp only [m] at hle_m
  have ha_r := residueAux_le_length a
  have hb_r := residueAux_le_length b
  omega

/-! ### Part 2: `domPlusOne`, closed invariant `inv`, and multiset/list helpers -/

/-- Relaxed prefix dominance allowing excess `+1` (for Lemma B). -/
def domPlusOne (a b : List ℕ) : Prop :=
  a.length = b.length ∧ b.sum = a.sum + 1 ∧ ∀ k, (b.take k).sum ≤ (a.take k).sum + 1

/-- Closed 2-branch invariant on `(a, b)` with `b.sum = a.sum + 2`. -/
def inv (a b : List ℕ) : Prop :=
  SortedDesc a ∧ SortedDesc b ∧ 2 ≤ a.length ∧ a.headD 0 + 1 < a.length ∧
  b.headD 0 ≤ a.headD 0 + 1 ∧
  ((∃ (x y : ℕ) (rem : List ℕ),
      x ≤ y ∧ (x :: y :: rem).Perm a ∧ ((x + 1) :: (y + 1) :: rem).Perm b ∧
      (0 < a.headD 0 →
        (b.headD 0 ≤ a.headD 0 ∧ x ≤ a.getD (a.headD 0) 0) ∨
        (b.headD 0 = a.headD 0 + 1 ∧ y = a.headD 0 ∧ x ≤ a.getD (a.headD 0 + 1) 0))) ∨
   (∃ (x : ℕ) (rem : List ℕ),
      0 < a.headD 0 ∧ (x :: rem).Perm a ∧ ((x + 2) :: rem).Perm b ∧
      x ≤ a.getD (a.headD 0 + 1) 0 ∧ x + 2 ≤ a.headD 0))

private lemma headD_eq_head {l : List ℕ} {a : ℕ} {tl : List ℕ} (h : l = a :: tl) :
    l.headD 0 = a := by
  subst h; rfl

private lemma sortedDesc_head_ge_all {l : List ℕ} (hl : SortedDesc l) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.headD 0 := by
  cases l with
  | nil => simp at hx
  | cons d rest =>
    rw [headD_eq_head rfl]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact sortedDesc_head_ge hl hx'

private lemma coe_cons_add (a : ℕ) (l : List ℕ) :
    ((a :: l : List ℕ) : Multiset ℕ) = {a} + (l : Multiset ℕ) := by
  ext x; simp

private lemma list_take_drop_coe (l : List ℕ) (k : ℕ) :
    (l : Multiset ℕ) = ↑(l.take k) + ↑(l.drop k) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [← Multiset.coe_add]

private lemma erase_add_singleton {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) :
    s = s.erase a + {a} := by
  rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha]

private lemma erase_erase_add_pair {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    s = (s.erase a).erase b + {a, b} := by
  calc s = s.erase a + {a} := erase_add_singleton ha
    _ = ((s.erase a).erase b + {b}) + {a} := by rw [← erase_add_singleton hb]
    _ = (s.erase a).erase b + {a, b} := by rw [coe_pair_add]; ac_rfl

private lemma headD_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : l.headD 0 ∈ l := by
  cases l <;> simp at hl ⊢

private lemma headD_mem_of_len_pos {l : List ℕ} (hl : 0 < l.length) : l.headD 0 ∈ l :=
  headD_mem_of_ne_nil (List.ne_nil_of_length_pos hl)



private lemma map_pair_eq (f : ℕ → ℕ) (a b : ℕ) :
    ({a, b} : Multiset ℕ).map f = {f a, f b} := by
  simp [Multiset.insert_eq_cons]

private lemma dom_cons_of_domPlusOne {d : ℕ} (hd : 1 ≤ d) {u v : List ℕ}
    (h : domPlusOne u v) : dom (d :: u) ((d - 1) :: v) := by
  refine ⟨by simp [h.1], by simp [List.sum_cons, h.2.1]; omega, fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.take_succ_cons, List.sum_cons]
    have hk := h.2.2 k'
    omega

private lemma domPlusOne_cons_of_dom {d : ℕ} {u v : List ℕ}
    (h : dom u v) : domPlusOne (d :: u) ((d + 1) :: v) := by
  refine ⟨by simp [h.1], by simp [List.sum_cons, h.2.1]; omega, fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.take_succ_cons, List.sum_cons]
    have hk := h.2.2 k'
    omega

private lemma domPlusOne_cons_same {d : ℕ} {u v : List ℕ}
    (h : domPlusOne u v) : domPlusOne (d :: u) (d :: v) := by
  refine ⟨by simp [h.1], by simp [List.sum_cons, h.2.1]; omega, fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.take_succ_cons, List.sum_cons]
    have hk := h.2.2 k'
    omega

private lemma multiset_set_single (l : List ℕ) (k : ℕ) (hk : k < l.length) (v : ℕ) :
    ((l.set k v : List ℕ) : Multiset ℕ) + {l[k]} = (l : Multiset ℕ) + {v} := by
  induction l generalizing k with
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

private lemma hh_multiset_split {d : ℕ} {rest : List ℕ} :
    ((havelHakimiStep (d :: rest) : List ℕ) : Multiset ℕ) =
      (↑(rest.take d) : Multiset ℕ).map (· - 1) + (↑(rest.drop d) : Multiset ℕ) := by
  unfold havelHakimiStep
  dsimp only
  rw [List.splitAt_eq]; dsimp only
  rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _), ← Multiset.coe_add, ← Multiset.map_coe]

private lemma hh_eq_of_split {d : ℕ} {rest : List ℕ} (hsorted : SortedDesc rest)
    {T D : Multiset ℕ} (hM : (rest : Multiset ℕ) = T + D) (hT : T.card = d)
    (htop : ∀ p ∈ T, ∀ q ∈ D, q ≤ p) :
    havelHakimiStep (d :: rest) = (T.map (· - 1) + D).sort (· ≥ ·) := by
  have hrest_eq : rest = (T + D).sort (· ≥ ·) :=
    sortedDesc_perm_eq hsorted (Multiset.pairwise_sort _ _)
      (Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, hM]))
  have hsp := sort_split_partition_of_top hT htop
  rw [← hrest_eq] at hsp
  refine sortedDesc_perm_eq (sortedDesc_havelHakimiStep _) (Multiset.pairwise_sort _ _) ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hh_multiset_split,
    hsp.1, hsp.2, Multiset.sort_eq, Multiset.sort_eq]

private lemma all_pos_take_of_filter_card {l : List ℕ} (hl : SortedDesc l) (d : ℕ)
    (hle : d ≤ l.length) (hcnt : d ≤ ((l : Multiset ℕ).filter (1 ≤ ·)).card) :
    ∀ x ∈ l.take d, 1 ≤ x := by
  intro x hx
  by_contra hx0
  push Not at hx0
  have hx_eq0 : x = 0 := by omega
  subst hx_eq0
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
  have hk_lt_d : k < d := lt_of_lt_of_le hk (List.length_take_le d l)
  have hk_lt_l : k < l.length := lt_of_lt_of_le hk_lt_d hle
  rw [List.getElem_take] at hget
  have hall0_drop : ∀ y ∈ l.drop k, y = 0 := by
    intro y hy
    rcases List.mem_iff_getElem.mp hy with ⟨r, hr, hy_eq⟩
    have hr_lt : k + r < l.length := by rw [List.length_drop] at hr; omega
    have hle_ant := sortedDesc_antitone hl (by omega : k ≤ k + r) hr_lt
    rw [List.getElem_drop] at hy_eq
    rw [hy_eq, hget] at hle_ant
    omega
  have hsub : ((l : Multiset ℕ).filter (1 ≤ ·)) ≤ ↑(l.take k) := by
    have hspl : (l : Multiset ℕ) = ↑(l.take k) + ↑(l.drop k) := list_take_drop_coe l k
    rw [hspl, Multiset.filter_add]
    have hzero : ((l.drop k : List ℕ) : Multiset ℕ).filter (1 ≤ ·) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro y hy
      rw [Multiset.mem_filter] at hy
      have hy0 := hall0_drop y hy.1
      omega
    rw [hzero, add_zero]
    exact Multiset.filter_le _ _
  have hcard := Multiset.card_le_card hsub
  simp only [Multiset.coe_card, List.length_take_of_le (le_of_lt hk_lt_l)] at hcard
  omega

private lemma filter_pos_card_take {l : List ℕ} (d : ℕ) (hle : d ≤ l.length)
    (hpos : ∀ x ∈ l.take d, 1 ≤ x) :
    d ≤ ((l : Multiset ℕ).filter (1 ≤ ·)).card := by
  have hspl : (l : Multiset ℕ) = ↑(l.take d) + ↑(l.drop d) := list_take_drop_coe l d
  rw [hspl, Multiset.filter_add, Multiset.card_add]
  have hflt : (↑(l.take d) : Multiset ℕ).filter (1 ≤ ·) = ↑(l.take d) := by
    rw [Multiset.filter_eq_self]
    intro x hx
    exact hpos x hx
  rw [hflt]
  simp only [Multiset.coe_card, List.length_take_of_le hle]
  omega

private lemma filter_pos_card_set_add_one (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    ((l : Multiset ℕ).filter (1 ≤ ·)).card ≤
      (((l.set j (l[j] + 1) : List ℕ) : Multiset ℕ).filter (1 ≤ ·)).card := by
  have hspl := multiset_set_single l j hj (l[j] + 1)
  have hflt := congrArg (fun M : Multiset ℕ => (M.filter (1 ≤ ·)).card) hspl
  simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at hflt
  split_ifs at hflt <;>
    simp only [Multiset.card_singleton, multiset_empty_card] at hflt <;> omega

private lemma filter_pos_card_set_pair_of_pos (l : List ℕ) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) (hge : 2 ≤ l[i]) :
    ((l : Multiset ℕ).filter (1 ≤ ·)).card ≤
      ((((l.set i (l[i] - 1)).set j (l[j] + 1) : List ℕ) : Multiset ℕ).filter (1 ≤ ·)).card := by
  have h1 := multiset_set_single l i hi (l[i] - 1)
  have hj1 : j < (l.set i (l[i] - 1)).length := by simpa using hj
  have h2 := multiset_set_single (l.set i (l[i] - 1)) j hj1 (l[j] + 1)
  rw [List.getElem_set_ne hij] at h2
  have hc1 := congrArg (fun M : Multiset ℕ => (M.filter (1 ≤ ·)).card) h1
  have hc2 := congrArg (fun M : Multiset ℕ => (M.filter (1 ≤ ·)).card) h2
  simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at hc1 hc2
  split_ifs at hc1 hc2 <;>
    simp only [Multiset.card_singleton, multiset_empty_card] at hc1 hc2 <;> omega

private lemma getD_of_count_ge_sortedDesc {l : List ℕ} (hl : SortedDesc l) {k v : ℕ}
    (hk : k < l.length) (hcnt : k + 1 ≤ ((l : Multiset ℕ).filter (v ≤ ·)).card) :
    v ≤ l.getD k 0 := by
  by_contra hlt
  push Not at hlt
  rw [getD_eq_getElem hk] at hlt
  have hsub : ((l : Multiset ℕ).filter (v ≤ ·)) ≤ ↑(l.take k) := by
    have hspl : (l : Multiset ℕ) = ↑(l.take k) + ↑(l.drop k) := list_take_drop_coe l k
    rw [hspl, Multiset.filter_add]
    have hzero : ((l.drop k : List ℕ) : Multiset ℕ).filter (v ≤ ·) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro y hy
      rw [Multiset.mem_filter] at hy
      rcases List.mem_iff_getElem.mp hy.1 with ⟨r, hr, hy_eq⟩
      have hr_lt : k + r < l.length := by rw [List.length_drop] at hr; omega
      have hle := sortedDesc_antitone hl (by omega : k ≤ k + r) hr_lt
      rw [List.getElem_drop] at hy_eq
      rw [hy_eq] at hle
      omega
    rw [hzero, add_zero]
    exact Multiset.filter_le _ _
  have hcard := Multiset.card_le_card hsub
  simp only [Multiset.coe_card, List.length_take_of_le (le_of_lt hk)] at hcard
  omega

/-- Shared helper constructing `inv A B` from a multiset pair shift `{p, q} → {p + 1, q + 1}` (`p ≤ q`). -/
private lemma inv_of_pair_shift {A B : List ℕ}
    (hA_s : SortedDesc A) (hB_s : SortedDesc B)
    (hA_len : 2 ≤ A.length) (hA_hd_lt : A.headD 0 + 1 < A.length)
    (R : Multiset ℕ) {p q : ℕ} (hpq : p ≤ q)
    (hA : (A : Multiset ℕ) = R + {p, q})
    (hB : (B : Multiset ℕ) = R + {p + 1, q + 1})
    (hcnt1 : 0 < A.headD 0 → A.headD 0 + 1 ≤ ((A : Multiset ℕ).filter (p ≤ ·)).card)
    (hcnt2 : 0 < A.headD 0 → B.headD 0 = A.headD 0 + 1 →
      A.headD 0 + 2 ≤ ((A : Multiset ℕ).filter (p ≤ ·)).card) :
    inv A B := by
  let rem := R.sort (· ≥ ·)
  have hrem_coe : (rem : Multiset ℕ) = R := Multiset.sort_eq _ _
  have hpermA : (p :: q :: rem).Perm A := by
    rw [← Multiset.coe_eq_coe, hA, coe_cons_add, coe_cons_add, hrem_coe, coe_pair_add]
    ac_rfl
  have hpermB : ((p + 1) :: (q + 1) :: rem).Perm B := by
    rw [← Multiset.coe_eq_coe, hB, coe_cons_add, coe_cons_add, hrem_coe, coe_pair_add]
    ac_rfl
  have hB_hd_le : B.headD 0 ≤ A.headD 0 + 1 := by
    by_cases hBne : B = []
    · simp [hBne]
    · have hmB := headD_mem_of_ne_nil hBne
      have hz : B.headD 0 ∈ ((p + 1) :: (q + 1) :: rem : List ℕ) := hpermB.mem_iff.mpr hmB
      rcases List.mem_cons.mp hz with h1 | h2
      · have hm : p ∈ A := hpermA.mem_iff.mp List.mem_cons_self
        have := sortedDesc_head_ge_all hA_s hm; omega
      · rcases List.mem_cons.mp h2 with h2 | h3
        · have hm : q ∈ A := hpermA.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
          have := sortedDesc_head_ge_all hA_s hm; omega
        · have hm : B.headD 0 ∈ A :=
            hpermA.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3))
          exact Nat.le_succ_of_le (sortedDesc_head_ge_all hA_s hm)
  have hcut : 0 < A.headD 0 →
      (B.headD 0 ≤ A.headD 0 ∧ p ≤ A.getD (A.headD 0) 0) ∨
      (B.headD 0 = A.headD 0 + 1 ∧ q = A.headD 0 ∧ p ≤ A.getD (A.headD 0 + 1) 0) := by
    intro hpos
    have hget1 : p ≤ A.getD (A.headD 0) 0 :=
      getD_of_count_ge_sortedDesc hA_s (by omega) (hcnt1 hpos)
    by_cases hbe : B.headD 0 ≤ A.headD 0
    · exact Or.inl ⟨hbe, hget1⟩
    · have hbeq : B.headD 0 = A.headD 0 + 1 := by omega
      right
      have hq_eq : q = A.headD 0 := by
        have hBne : B ≠ [] := fun h0 => by simp [h0] at hbeq
        have hmemB : A.headD 0 + 1 ∈ B := hbeq ▸ headD_mem_of_ne_nil hBne
        have hz : A.headD 0 + 1 ∈ ((p + 1) :: (q + 1) :: rem : List ℕ) :=
          hpermB.mem_iff.mpr hmemB
        rcases List.mem_cons.mp hz with h1 | h2
        · have hm : q ∈ A := hpermA.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
          have := sortedDesc_head_ge_all hA_s hm
          omega
        · rcases List.mem_cons.mp h2 with h2 | h3
          · have hm : q ∈ A := hpermA.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
            have := sortedDesc_head_ge_all hA_s hm
            omega
          · have hm : A.headD 0 + 1 ∈ A :=
              hpermA.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3))
            have := sortedDesc_head_ge_all hA_s hm
            omega
      exact ⟨hbeq, hq_eq, getD_of_count_ge_sortedDesc hA_s hA_hd_lt (hcnt2 hpos hbeq)⟩
  exact ⟨hA_s, hB_s, hA_len, hA_hd_lt, hB_hd_le, Or.inl ⟨p, q, rem, hpq, hpermA, hpermB, hcut⟩⟩

/-! ### Part 3: Reduction lemmas for `ElemStep` (`1 ≤ i` and `i = 0`) and `inv` step -/

/-- If `ValidHH a` and `ElemStep a s` with `1 ≤ i`, then `s` keeps the same head,
preserves top-`d` positivity, and satisfies `dom (havelHakimiStep a) (havelHakimiStep s)`. -/
private lemma elemStep_ge1_step {a s : List ℕ} (ha : ValidHH a) (hs : ElemStep a s)
    (hi_ge1 : ∀ i j (hi : i < a.length) (hj : j < a.length),
      i < j → a[j] + 2 ≤ a[i] →
      (∀ i' (hi' : i' < a.length), i < i' → a[i'] < a[i]) →
      (∀ j' (hj' : j' < j), a[j] < a[j']'(lt_trans hj' hj)) →
      s = (a.set i (a[i] - 1)).set j (a[j] + 1) → 1 ≤ i) :
    ∃ d rest_a rest_s,
      a = (d + 1) :: rest_a ∧ s = (d + 1) :: rest_s ∧
      SortedDesc s ∧ d + 1 ≤ rest_s.length ∧ (∀ x ∈ rest_s.take (d + 1), 1 ≤ x) ∧
      dom (havelHakimiStep a) (havelHakimiStep s) := by
  rcases hs with ⟨i, j, hi, hj, hij, hgap, hi_max, hj_min, rfl⟩
  have hi1 : 1 ≤ i := hi_ge1 i j hi hj hij hgap hi_max hj_min rfl
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨d0, rest_a, rfl⟩ := List.exists_cons_of_ne_nil ha_ne
  have hha := validHH_sortedDesc ha
  have hdd : 1 ≤ d0 := by
    have hle := sortedDesc_antitone hha (Nat.zero_le i) hi
    simp only [List.getElem_cons_zero] at hle
    omega
  obtain ⟨d, rfl⟩ : ∃ d, d0 = d + 1 := ⟨d0 - 1, by omega⟩
  have ha_rw := ha
  rw [ValidHH] at ha_rw
  have hlen_d : d + 1 ≤ rest_a.length := ha_rw.2.1
  have hpos_d : ∀ x ∈ rest_a.take (d + 1), 1 ≤ x := ha_rw.2.2.1
  let i' := i - 1
  let j' := j - 1
  have hi' : i' < rest_a.length := by simp only [List.length_cons] at hi; omega
  have hj' : j' < rest_a.length := by simp only [List.length_cons] at hj; omega
  have hij' : i' < j' := by omega
  have hi_eq : ((d + 1) :: rest_a)[i] = rest_a[i'] := by
    cases i with | zero => omega | succ k => simp [i']
  have hj_eq : ((d + 1) :: rest_a)[j] = rest_a[j'] := by
    cases j with | zero => omega | succ k => simp [j']
  have hgap' : rest_a[j'] + 2 ≤ rest_a[i'] := by omega
  let rest_s := (rest_a.set i' (rest_a[i'] - 1)).set j' (rest_a[j'] + 1)
  have hs_cons : (((d + 1) :: rest_a).set i (((d + 1) :: rest_a)[i] - 1)).set j
      (((d + 1) :: rest_a)[j] + 1) = (d + 1) :: rest_s := by
    cases i with
    | zero => omega
    | succ i0 =>
      cases j with
      | zero => omega
      | succ j0 => simp [rest_s, i', j', hi_eq, hj_eq]
  have hs_sorted : SortedDesc ((d + 1) :: rest_s) := by
    rw [← hs_cons]
    exact elemStep_sortedDesc hha ⟨i, j, hi, hj, hij, hgap, hi_max, hj_min, rfl⟩
  have hlen_rs : d + 1 ≤ rest_s.length := by simp [rest_s, hlen_d]
  have hpos_rs : ∀ x ∈ rest_s.take (d + 1), 1 ≤ x := by
    refine all_pos_take_of_filter_card (sortedDesc_tail hs_sorted) (d + 1) hlen_rs ?_
    exact le_trans (filter_pos_card_take (d + 1) hlen_d hpos_d)
      (filter_pos_card_set_pair_of_pos rest_a i' j' hi' hj' (ne_of_lt hij') (by omega))
  have hi'_max : ∀ k (hk : k < rest_a.length), i' < k → rest_a[k] < rest_a[i'] := by
    intro k hk hik
    have hk1 : k + 1 < ((d + 1) :: rest_a).length := by simp [hk]
    have h1 := hi_max (k + 1) hk1 (by omega)
    rwa [List.getElem_cons_succ, hi_eq] at h1
  have hj'_min : ∀ k (hk : k < j'), rest_a[j'] < rest_a[k]'(lt_trans hk hj') := by
    intro k hk
    have h1 := hj_min (k + 1) (by omega)
    simpa [hj_eq] using h1
  let T_a : Multiset ℕ := ↑(rest_a.take (d + 1))
  let D_a : Multiset ℕ := ↑(rest_a.drop (d + 1))
  have hsplit_a : (rest_a : Multiset ℕ) = T_a + D_a :=
    list_take_drop_coe rest_a (d + 1)
  have hT_card : T_a.card = d + 1 := by simp [T_a, List.length_take_of_le hlen_d]
  have htop_a : ∀ p ∈ T_a, ∀ q ∈ D_a, q ≤ p := by
    intro p hp q hq
    rcases List.mem_iff_getElem.mp hp with ⟨rp, hrp, rfl⟩
    rcases List.mem_iff_getElem.mp hq with ⟨rq, hrq, rfl⟩
    have hrp1 : rp < d + 1 := lt_of_lt_of_le hrp (List.length_take_le _ _)
    have hrq1 : (d + 1) + rq < rest_a.length := by rw [List.length_drop] at hrq; omega
    simp only [List.getElem_take, List.getElem_drop]
    exact sortedDesc_antitone (sortedDesc_tail hha) (by omega) hrq1
  have hHa_eq : havelHakimiStep ((d + 1) :: rest_a) = (T_a.map (· - 1) + D_a).sort (· ≥ ·) :=
    hh_eq_of_split (sortedDesc_tail hha) hsplit_a hT_card htop_a
  have hsplit_s : (rest_s : Multiset ℕ) + {rest_a[i'], rest_a[j']} =
      (rest_a : Multiset ℕ) + {rest_a[i'] - 1, rest_a[j'] + 1} := by
    have h1 := multiset_set_single rest_a i' hi' (rest_a[i'] - 1)
    have hj1 : j' < (rest_a.set i' (rest_a[i'] - 1)).length := by simpa using hj'
    have h2 := multiset_set_single (rest_a.set i' (rest_a[i'] - 1)) j' hj1 (rest_a[j'] + 1)
    rw [List.getElem_set_ne (ne_of_lt hij')] at h2
    calc (rest_s : Multiset ℕ) + {rest_a[i'], rest_a[j']}
        = (rest_s : Multiset ℕ) + {rest_a[j']} + {rest_a[i']} := by
            simp only [coe_pair_add]; ac_rfl
      _ = ((rest_a.set i' (rest_a[i'] - 1) : List ℕ) : Multiset ℕ) + {rest_a[j'] + 1} +
            {rest_a[i']} := by rw [h2]
      _ = ((rest_a.set i' (rest_a[i'] - 1) : List ℕ) : Multiset ℕ) + {rest_a[i']} +
            {rest_a[j'] + 1} := by ac_rfl
      _ = (rest_a : Multiset ℕ) + {rest_a[i'] - 1, rest_a[j'] + 1} := by
            rw [h1]; simp only [coe_pair_add]; ac_rfl
  have hdom_hh : dom (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_s)) := by
    by_cases hj_in : j' < d + 1
    · have hi_in : i' < d + 1 := lt_trans hij' hj_in
      have hi_mem : rest_a[i'] ∈ T_a := List.mem_iff_getElem.mpr
        ⟨i', by simp [hi_in, hlen_d], List.getElem_take⟩
      have hj_mem : rest_a[j'] ∈ (T_a.erase rest_a[i']) := by
        have hne_val : rest_a[j'] ≠ rest_a[i'] := by have := hi'_max j' hj' hij'; omega
        rw [Multiset.mem_erase_of_ne hne_val]
        exact List.mem_iff_getElem.mpr ⟨j', by simp [hj_in, hlen_d], List.getElem_take⟩
      let T0 := (T_a.erase rest_a[i']).erase rest_a[j']
      have hTa_eq : T_a = T0 + {rest_a[i'], rest_a[j']} := by
        have h1 := Multiset.cons_erase hi_mem
        have h2 := Multiset.cons_erase hj_mem
        rw [← h1, ← h2]; simp only [T0, coe_pair_add, ← Multiset.singleton_add]; ac_rfl
      let T_s := T0 + {rest_a[i'] - 1, rest_a[j'] + 1}
      have hTs_card : T_s.card = d + 1 := by
        have := congrArg Multiset.card hTa_eq
        simp only [Multiset.card_add, Multiset.card_pair, hT_card] at this
        simp [T_s, ← this]
      have hsplit_s' : (rest_s : Multiset ℕ) = T_s + D_a := by
        apply add_right_cancel (b := {rest_a[i'], rest_a[j']})
        rw [hsplit_s, hsplit_a, hTa_eq]
        simp only [T_s, coe_pair_add]; ac_rfl
      have htop_s : ∀ p ∈ T_s, ∀ q ∈ D_a, q ≤ p := by
        intro p hp q hq
        rcases Multiset.mem_add.mp hp with hp0 | hp12
        · exact htop_a p (by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0)) q hq
        · have hq_le_j : q ≤ rest_a[j'] :=
            htop_a _ (by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inr (by simp))) q hq
          simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at hp12
          rcases hp12 with rfl | rfl <;> omega
      have hHs_eq := hh_eq_of_split (sortedDesc_tail hs_sorted) hsplit_s' hTs_card htop_s
      have h1_j : 1 ≤ rest_a[j'] := hpos_d _ (List.mem_iff_getElem.mpr
        ⟨j', by simp [hj_in, hlen_d], List.getElem_take⟩)
      let R := T0.map (· - 1) + D_a
      have hM1 : T_a.map (· - 1) + D_a = R + {rest_a[i'] - 1, rest_a[j'] - 1} := by
        rw [hTa_eq, Multiset.map_add, map_pair_eq]
        simp only [R, coe_pair_add]; ac_rfl
      have hM2 : T_s.map (· - 1) + D_a = R + {rest_a[i'] - 1 - 1, rest_a[j']} := by
        have hsub : rest_a[j'] + 1 - 1 = rest_a[j'] := by omega
        simp only [T_s, Multiset.map_add, Multiset.map_singleton, R, coe_pair_add]
        rw [hsub]
        ac_rfl
      rw [hHa_eq, hHs_eq, hM1, hM2]
      exact dom_transfer_elem R h1_j (by omega : rest_a[j'] ≤ rest_a[i'] - 1)
    · have hj_ge : d + 1 ≤ j' := Nat.le_of_not_gt hj_in
      by_cases hi_in : i' < d + 1
      · have hi_mem : rest_a[i'] ∈ T_a := List.mem_iff_getElem.mpr
          ⟨i', by simp [hi_in, hlen_d], List.getElem_take⟩
        have hj_mem : rest_a[j'] ∈ D_a := by
          have : rest_a[j'] = (rest_a.drop (d + 1))[j' - (d + 1)]'(by rw [List.length_drop]; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [this]; exact List.getElem_mem _
        let T0 := T_a.erase rest_a[i']
        let D0 := D_a.erase rest_a[j']
        have hTa_eq : T_a = T0 + {rest_a[i']} := by
          exact erase_add_singleton hi_mem
        have hDa_eq : D_a = D0 + {rest_a[j']} := by
          exact erase_add_singleton hj_mem
        let T_s := T0 + {rest_a[i'] - 1}
        let D_s := D0 + {rest_a[j'] + 1}
        have hTs_card : T_s.card = d + 1 := by
          have := congrArg Multiset.card hTa_eq
          simp only [Multiset.card_add, Multiset.card_singleton, hT_card] at this
          simp [T_s, ← this]
        have hsplit_s' : (rest_s : Multiset ℕ) = T_s + D_s := by
          apply add_right_cancel (b := {rest_a[i'], rest_a[j']})
          rw [hsplit_s, hsplit_a, hTa_eq, hDa_eq]
          simp only [T_s, D_s, coe_pair_add]; ac_rfl
        have htop_s : ∀ p ∈ T_s, ∀ q ∈ D_s, q ≤ p := by
          have hlt_d : rest_a[d + 1] < rest_a[i'] := hi'_max (d + 1) (by omega) hi_in
          have hlt_j : rest_a[j'] < rest_a[d] := hj'_min d (by omega)
          intro p hp q hq
          have hq_le_t : ∀ q0 ∈ D0, q0 ≤ rest_a[d + 1] := by
            intro q0 hq0
            have hq0D : q0 ∈ D_a := by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0)
            rcases List.mem_iff_getElem.mp hq0D with ⟨r, hr, rfl⟩
            rw [List.getElem_drop]
            exact sortedDesc_antitone (sortedDesc_tail hha) (by omega) (by rw [List.length_drop] at hr; omega)
          have hu_le_p : ∀ p0 ∈ T0, rest_a[d] ≤ p0 := by
            intro p0 hp0
            have hp0T : p0 ∈ T_a := by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0)
            rcases List.mem_iff_getElem.mp hp0T with ⟨r, hr, rfl⟩
            have hr1 : r < d + 1 := lt_of_lt_of_le hr (List.length_take_le _ _)
            rw [List.getElem_take]
            exact sortedDesc_antitone (sortedDesc_tail hha) (by omega) hlen_d
          rcases Multiset.mem_add.mp hp with hp0 | hp1 <;>
            rcases Multiset.mem_add.mp hq with hq0 | hq1
          · exact htop_a p (by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0))
              q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))
          · rw [Multiset.mem_singleton] at hq1; subst hq1; have := hu_le_p p hp0; omega
          · rw [Multiset.mem_singleton] at hp1; subst hp1; have := hq_le_t q hq0; omega
          · rw [Multiset.mem_singleton] at hp1 hq1; subst hp1 hq1; omega
        have hHs_eq := hh_eq_of_split (sortedDesc_tail hs_sorted) hsplit_s' hTs_card htop_s
        let R := T0.map (· - 1) + D0
        have hM1 : T_a.map (· - 1) + D_a = R + {rest_a[i'] - 1, rest_a[j']} := by
          rw [hTa_eq, hDa_eq, Multiset.map_add, Multiset.map_singleton]
          simp only [R, coe_pair_add]; ac_rfl
        have hM2 : T_s.map (· - 1) + D_s = R + {rest_a[i'] - 1 - 1, rest_a[j'] + 1} := by
          simp only [T_s, D_s, Multiset.map_add, Multiset.map_singleton, R, coe_pair_add]; ac_rfl
        rw [hHa_eq, hHs_eq, hM1, hM2]
        have hsub : rest_a[j'] + 1 - 1 = rest_a[j'] := by omega
        simpa [hsub] using dom_transfer_elem R (by omega : 1 ≤ rest_a[j'] + 1)
          (by omega : rest_a[j'] + 1 ≤ rest_a[i'] - 1)
      · have hi_ge : d + 1 ≤ i' := Nat.le_of_not_gt hi_in
        have hi_mem : rest_a[i'] ∈ D_a := by
          have : rest_a[i'] = (rest_a.drop (d + 1))[i' - (d + 1)]'(by rw [List.length_drop]; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [this]; exact List.getElem_mem _
        have hj_mem : rest_a[j'] ∈ D_a.erase rest_a[i'] := by
          have hne_val : rest_a[j'] ≠ rest_a[i'] := by have := hi'_max j' hj' hij'; omega
          rw [Multiset.mem_erase_of_ne hne_val]
          have : rest_a[j'] = (rest_a.drop (d + 1))[j' - (d + 1)]'(by rw [List.length_drop]; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [this]; exact List.getElem_mem _
        let D0 := (D_a.erase rest_a[i']).erase rest_a[j']
        have hDa_eq : D_a = D0 + {rest_a[i'], rest_a[j']} := by
          have h1 := Multiset.cons_erase hi_mem
          have h2 := Multiset.cons_erase hj_mem
          rw [← h1, ← h2]; simp only [D0, coe_pair_add, ← Multiset.singleton_add]; ac_rfl
        let D_s := D0 + {rest_a[i'] - 1, rest_a[j'] + 1}
        have hsplit_s' : (rest_s : Multiset ℕ) = T_a + D_s := by
          apply add_right_cancel (b := {rest_a[i'], rest_a[j']})
          rw [hsplit_s, hsplit_a, hDa_eq]; simp only [D_s, coe_pair_add]; ac_rfl
        have htop_s : ∀ p ∈ T_a, ∀ q ∈ D_s, q ≤ p := by
          have hlt_j : rest_a[j'] < rest_a[d] := hj'_min d (by omega)
          intro p hp q hq
          have hp_ge_u : rest_a[d] ≤ p := by
            rcases List.mem_iff_getElem.mp hp with ⟨r, hr, rfl⟩
            have hr1 : r < d + 1 := lt_of_lt_of_le hr (List.length_take_le _ _)
            rw [List.getElem_take]
            exact sortedDesc_antitone (sortedDesc_tail hha) (by omega) hlen_d
          rcases Multiset.mem_add.mp hq with hq0 | hq12
          · exact htop_a p hp q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))
          · simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at hq12
            rcases hq12 with rfl | rfl
            · have := htop_a p hp rest_a[i'] (by rw [hDa_eq]; simp); omega
            · omega
        have hHs_eq := hh_eq_of_split (sortedDesc_tail hs_sorted) hsplit_s' hT_card htop_s
        let R := T_a.map (· - 1) + D0
        have hM1 : T_a.map (· - 1) + D_a = R + {rest_a[i'], rest_a[j']} := by
          rw [hDa_eq]; simp only [R, coe_pair_add]; ac_rfl
        have hM2 : T_a.map (· - 1) + D_s = R + {rest_a[i'] - 1, rest_a[j'] + 1} := by
          simp only [R, D_s, coe_pair_add]; ac_rfl
        rw [hHa_eq, hHs_eq, hM1, hM2]
        have hsub : rest_a[j'] + 1 - 1 = rest_a[j'] := by omega
        simpa [hsub] using dom_transfer_elem R (by omega : 1 ≤ rest_a[j'] + 1)
          (by omega : rest_a[j'] + 1 ≤ rest_a[i'])
  exact ⟨d, rest_a, rest_s, rfl, hs_cons, hs_cons.symm ▸ hs_sorted, hlen_rs, hpos_rs,
    hs_cons.symm ▸ hdom_hh⟩

/-- If `ValidHH a` and `ElemStep a s` with `i = 0`, then `s` has `1 ≤ s.headD 0`,
preserves length/positivity, and satisfies `inv (havelHakimiStep a) (havelHakimiStep s)`. -/
private lemma elemStep_zero_step {a s : List ℕ} (ha : ValidHH a)
    {j : ℕ} (hi0 : 0 < a.length) (hj : j < a.length) (hij0 : 0 < j)
    (hgap : a[j] + 2 ≤ a[0])
    (hi_max : ∀ i' (hi' : i' < a.length), 0 < i' → a[i'] < a[0])
    (hj_min : ∀ j' (hj' : j' < j), a[j] < a[j']'(lt_trans hj' hj))
    (hs_eq : s = (a.set 0 (a[0] - 1)).set j (a[j] + 1)) :
    ∃ d rest_a rest_s,
      1 ≤ d ∧ a = (d + 1) :: rest_a ∧ s = d :: rest_s ∧
      SortedDesc s ∧ d ≤ rest_s.length ∧ (∀ x ∈ rest_s.take d, 1 ≤ x) ∧
      inv (havelHakimiStep a) (havelHakimiStep s) := by
  have hs_step : ElemStep a s := ⟨0, j, hi0, hj, hij0, hgap, hi_max, hj_min, hs_eq⟩
  have hs_sorted : SortedDesc s := elemStep_sortedDesc (validHH_sortedDesc ha) hs_step
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos hi0
  obtain ⟨d0, rest_a, rfl⟩ := List.exists_cons_of_ne_nil ha_ne
  have hha := validHH_sortedDesc ha
  have hdd : 2 ≤ d0 := by simp at hgap; omega
  obtain ⟨d, rfl⟩ : ∃ d, d0 = d + 1 := ⟨d0 - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have ha_rw := ha
  rw [ValidHH] at ha_rw
  have hlen_d1 : d + 1 ≤ rest_a.length := ha_rw.2.1
  have hpos_d1 : ∀ x ∈ rest_a.take (d + 1), 1 ≤ x := ha_rw.2.2.1
  let j0 := j - 1
  have hj0 : j0 < rest_a.length := by simp only [List.length_cons] at hj; omega
  have hj_eq : ((d + 1) :: rest_a)[j] = rest_a[j0] := by
    cases j with | zero => omega | succ k => simp [j0]
  let rest_s := rest_a.set j0 (rest_a[j0] + 1)
  have hs_cons : s = d :: rest_s := by
    rw [hs_eq]
    cases j with
    | zero => omega
    | succ k => simp [rest_s, j0, hj_eq]
  have hlen_rs : d ≤ rest_s.length := by simp [rest_s]; omega
  have hpos_rs : ∀ x ∈ rest_s.take d, 1 ≤ x := by
    refine all_pos_take_of_filter_card (hs_cons ▸ hs_sorted |> sortedDesc_tail) d hlen_rs ?_
    have h1 := filter_pos_card_take (d + 1) hlen_d1 hpos_d1
    have h2 := filter_pos_card_set_add_one rest_a j0 hj0
    change ((rest_a : Multiset ℕ).filter (1 ≤ ·)).card ≤
      ((rest_s : Multiset ℕ).filter (1 ≤ ·)).card at h2
    omega
  have hr0_lt : rest_a[0]'(by omega) < d + 1 := hi_max 1 (by simp; omega) (by omega)
  have hj0_min : ∀ k (hk : k < j0), rest_a[j0] < rest_a[k]'(lt_trans hk hj0) := by
    intro k hk
    have h1 := hj_min (k + 1) (by omega)
    simpa [hj_eq] using h1
  let T_a : Multiset ℕ := ↑(rest_a.take d)
  let u := rest_a[d]'(by omega)
  let D_a : Multiset ℕ := ↑(rest_a.drop (d + 1))
  have hu_pos : 1 ≤ u := hpos_d1 u (by
    have : u = (rest_a.take (d + 1))[d]'(by simp; omega) := by rw [List.getElem_take]
    rw [this]; exact List.getElem_mem _)
  have hTa1 : (↑(rest_a.take (d + 1)) : Multiset ℕ) = T_a + {u} := by
    have hltake := List.take_add_one (l := rest_a) (i := d)
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some] at hltake
    have hcoe := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hltake
    dsimp only [T_a, u]
    rw [hcoe, ← Multiset.coe_add, Multiset.coe_singleton]
  have hsplit_a1 : (rest_a : Multiset ℕ) = (T_a + {u}) + D_a := by
    have hspl := congrArg (fun l : List ℕ => (l : Multiset ℕ)) (List.take_append_drop (d + 1) rest_a)
    rw [← hTa1]; dsimp only [D_a]; rw [Multiset.coe_add]; exact hspl.symm
  have hTa_card : T_a.card = d := by simp [T_a, List.length_take_of_le (by omega : d ≤ rest_a.length)]
  have hTa1_card : (T_a + {u}).card = d + 1 := by simp [hTa_card]
  have htop_a1 : ∀ p ∈ T_a + {u}, ∀ q ∈ D_a, q ≤ p := by
    intro p hp q hq
    rw [← hTa1] at hp
    rcases List.mem_iff_getElem.mp hp with ⟨rp, hrp, rfl⟩
    rcases List.mem_iff_getElem.mp hq with ⟨rq, hrq, rfl⟩
    have hrp1 : rp < d + 1 := lt_of_lt_of_le hrp (List.length_take_le _ _)
    have hrq1 : (d + 1) + rq < rest_a.length := by rw [List.length_drop] at hrq; omega
    simp only [List.getElem_take, List.getElem_drop]
    exact sortedDesc_antitone (sortedDesc_tail hha) (by omega) hrq1
  have hHa_eq : havelHakimiStep ((d + 1) :: rest_a) =
      (T_a.map (· - 1) + {u - 1} + D_a).sort (· ≥ ·) := by
    have h := hh_eq_of_split (sortedDesc_tail hha) hsplit_a1 hTa1_card htop_a1
    simpa [Multiset.map_add, add_assoc] using h
  have hHa_sorted : SortedDesc (havelHakimiStep ((d + 1) :: rest_a)) :=
    sortedDesc_havelHakimiStep _
  have hHs_sorted : SortedDesc (havelHakimiStep (d :: rest_s)) :=
    sortedDesc_havelHakimiStep _
  have hHa_coe : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) =
      T_a.map (· - 1) + {u - 1} + D_a := by rw [hHa_eq, Multiset.sort_eq]
  have hHa_len : 2 ≤ (havelHakimiStep ((d + 1) :: rest_a)).length := by
    rw [havelHakimiStep_length_cons]; omega
  have hHa_hd_le : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 ≤ d := by
    have hm : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 ∈ T_a.map (· - 1) + {u - 1} + D_a := by
      rw [← hHa_coe]; exact headD_mem_of_len_pos (by omega)
    rcases Multiset.mem_add.mp hm with hz1 | hzD
    · rcases Multiset.mem_add.mp hz1 with hzT | hzu
      · rcases Multiset.mem_map.mp hzT with ⟨w, hw, hw_eq⟩
        have hw_mem : w ∈ rest_a := List.mem_of_mem_take (Multiset.mem_coe.mp hw)
        have := sortedDesc_head_ge hha hw_mem; omega
      · rw [Multiset.mem_singleton] at hzu
        have hu_mem : rest_a[d]'(by omega) ∈ rest_a := List.getElem_mem _
        have := sortedDesc_head_ge hha hu_mem; omega
    · have hz_mem : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 ∈ rest_a :=
        List.mem_of_mem_drop (Multiset.mem_coe.mp hzD)
      rcases List.mem_iff_getElem.mp hz_mem with ⟨k, hk, hget⟩
      have := sortedDesc_antitone (sortedDesc_tail hha) (Nat.zero_le k) hk
      omega
  have hHa_hd_lt_len : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 1 <
      (havelHakimiStep ((d + 1) :: rest_a)).length := by
    rw [havelHakimiStep_length_cons]
    by_cases hlen2 : d + 2 ≤ rest_a.length
    · omega
    · have hlen_eq : rest_a.length = d + 1 := by omega
      have hDa0 : D_a = 0 := by simp [D_a, List.drop_eq_nil_of_le (by omega : d + 1 ≥ rest_a.length)]
      have hhd_le_d1 : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 ≤ d - 1 := by
        have hm : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 ∈ T_a.map (· - 1) + {u - 1} + D_a := by
          rw [← hHa_coe]; exact headD_mem_of_len_pos (by omega)
        rw [hDa0, add_zero] at hm
        rcases Multiset.mem_add.mp hm with hzT | hzu
        · rcases Multiset.mem_map.mp hzT with ⟨w, hw, hw_eq⟩
          have hw_mem : w ∈ rest_a := List.mem_of_mem_take (Multiset.mem_coe.mp hw)
          rcases List.mem_iff_getElem.mp hw_mem with ⟨kw, hkw, rfl⟩
          have hle_r0 := sortedDesc_antitone (sortedDesc_tail hha) (Nat.zero_le kw) hkw
          omega
        · rw [Multiset.mem_singleton] at hzu
          have hle_r0 := sortedDesc_antitone (sortedDesc_tail hha) (Nat.zero_le d) (by omega : d < rest_a.length)
          omega
      omega
  have hu_le_Ta : ∀ p ∈ T_a, u ≤ p := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨r, hr, rfl⟩
    have hr1 : r < d := lt_of_lt_of_le hr (List.length_take_le _ _)
    rw [List.getElem_take]
    exact sortedDesc_antitone (sortedDesc_tail hha) (by omega) (by omega)
  have hHa_all_pos : ∀ z ∈ T_a, 1 ≤ z := fun z hz => le_trans hu_pos (hu_le_Ta z hz)
  have hDa_le_u : ∀ q ∈ D_a, q ≤ u := fun q hq => htop_a1 u (by simp) q hq
  have hTa_flt_le : ∀ v : ℕ, v ≤ u - 1 →
      (T_a.map (· - 1)).filter (v ≤ ·) = T_a.map (· - 1) := by
    intro v hv
    rw [Multiset.filter_eq_self]
    intro w hw; rcases Multiset.mem_map.mp hw with ⟨p, hp, rfl⟩
    have := hu_le_Ta p hp; omega
  by_cases hj_gt : d + 1 ≤ j0
  · let x := rest_a[j0]
    have hx_mem : x ∈ D_a := by
      dsimp only [x]
      have : rest_a[j0] = (rest_a.drop (d + 1))[j0 - (d + 1)]'(by rw [List.length_drop]; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    let D0 := D_a.erase x
    have hDa_eq : D_a = D0 + {x} := by exact erase_add_singleton hx_mem
    let D_s := D0 + {u, x + 1}
    have hsplit_rs : (rest_s : Multiset ℕ) = T_a + D_s := by
      apply add_right_cancel (b := {x})
      calc (rest_s : Multiset ℕ) + {x} = (rest_a : Multiset ℕ) + {x + 1} :=
            multiset_set_single rest_a j0 hj0 (x + 1)
        _ = T_a + (D0 + {u, x + 1}) + {x} := by
            rw [hsplit_a1, hDa_eq]; simp only [coe_pair_add]; ac_rfl
    have hlt_u : x < u := hj0_min d (by omega)
    have htop_s : ∀ p ∈ T_a, ∀ q ∈ D_s, q ≤ p := by
      intro p hp q hq
      have hpu := hu_le_Ta p hp
      rcases Multiset.mem_add.mp hq with hq0 | hq12
      · exact le_trans (hDa_le_u q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))) hpu
      · simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at hq12
        rcases hq12 with rfl | rfl <;> omega
    have hHs_eq := hh_eq_of_split (hs_cons ▸ hs_sorted |> sortedDesc_tail) hsplit_rs hTa_card htop_s
    let R := T_a.map (· - 1) + D0
    let y := u - 1
    have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {x, y} := by
      rw [hHa_coe, hDa_eq]; simp only [R, y, coe_pair_add]; ac_rfl
    have hB : (havelHakimiStep (d :: rest_s) : Multiset ℕ) = R + {x + 1, y + 1} := by
      have hy1 : y + 1 = u := Nat.sub_add_cancel hu_pos
      rw [hHs_eq, Multiset.sort_eq, hy1]; simp only [R, D_s, coe_pair_add]; ac_rfl
    have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep (d :: rest_s)) := by
      refine inv_of_pair_shift hHa_sorted hHs_sorted hHa_len hHa_hd_lt_len R (by omega : x ≤ y) hA hB
        (fun _ => ?_) (fun _ _ => ?_)
      · rw [hHa_coe, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
          hTa_flt_le x (by omega), Multiset.card_map, hTa_card]
        have huf : ({u - 1} : Multiset ℕ).filter (x ≤ ·) = {u - 1} := by
          rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
        rw [huf, Multiset.card_singleton]; omega
      · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
          Multiset.card_add, Multiset.card_add, Multiset.card_add,
          hTa_flt_le x (by omega), Multiset.card_map, hTa_card]
        have huf : ({u - 1} : Multiset ℕ).filter (x ≤ ·) = {u - 1} := by
          rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
        have hxf : ({x} : Multiset ℕ).filter (x ≤ ·) = {x} := by
          rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
        rw [huf, hxf, Multiset.card_singleton, Multiset.card_singleton]; omega
    exact ⟨d, rest_a, rest_s, hd1, rfl, hs_cons, hs_sorted, hlen_rs, hpos_rs, hs_cons ▸ hinv_hh⟩
  · have hj0_le_d : j0 ≤ d := Nat.le_of_not_gt hj_gt
    by_cases hj_eq_d : j0 = d
    · let T_s := T_a
      let D_s := D_a + {u + 1}
      have hsplit_rs : (rest_s : Multiset ℕ) = T_s + D_s := by
        apply add_right_cancel (b := {u})
        calc (rest_s : Multiset ℕ) + {u} = (rest_a : Multiset ℕ) + {u + 1} := by
              have := multiset_set_single rest_a j0 hj0 (rest_a[j0] + 1)
              simpa [rest_s, hj_eq_d, u] using this
          _ = T_a + (D_a + {u + 1}) + {u} := by rw [hsplit_a1]; ac_rfl
      have htop_s : ∀ p ∈ T_s, ∀ q ∈ D_s, q ≤ p := by
        intro p hp q hq
        rcases Multiset.mem_add.mp hq with hqD | hqu
        · exact htop_a1 p (Multiset.mem_add.mpr (Or.inl hp)) q hqD
        · rw [Multiset.mem_singleton] at hqu; subst hqu
          have hp_gt : rest_a[j0] < p := by
            rcases List.mem_iff_getElem.mp hp with ⟨r, hr, rfl⟩
            have hr1 : r < d := lt_of_lt_of_le hr (List.length_take_le _ _)
            rw [List.getElem_take]
            exact hj0_min r (by omega)
          have hu_eq : rest_a[j0] = u := by simp [u, hj_eq_d]
          omega
      have hHs_eq := hh_eq_of_split (hs_cons ▸ hs_sorted |> sortedDesc_tail) hsplit_rs hTa_card htop_s
      have hHs_coe : (havelHakimiStep (d :: rest_s) : Multiset ℕ) =
          T_a.map (· - 1) + {u + 1} + D_a := by rw [hHs_eq, Multiset.sort_eq]; simp only [T_s, D_s]; ac_rfl
      have hr0_gt_u : u < rest_a[0]'(by omega) := by
        have := hj0_min 0 (by omega : 0 < j0)
        simpa [u, hj_eq_d] using this
      have hr0m1_mem : rest_a[0]'(by omega) - 1 ∈ havelHakimiStep ((d + 1) :: rest_a) := by
        rw [← Multiset.mem_coe, hHa_coe]
        refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ?_)))
        refine Multiset.mem_map.mpr ⟨rest_a[0]'(by omega), ?_, rfl⟩
        have : rest_a[0]'(by omega) = (rest_a.take d)[0]'(by simp; omega) := by rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      have hhd_ge_u : u ≤ (havelHakimiStep ((d + 1) :: rest_a)).headD 0 := by
        have := sortedDesc_head_ge_all hHa_sorted hr0m1_mem; omega
      by_cases hhd_ge_u1 : u + 1 ≤ (havelHakimiStep ((d + 1) :: rest_a)).headD 0
      · let x := u - 1
        let rem := (T_a.map (· - 1) + D_a).sort (· ≥ ·)
        have hrem_coe : (rem : Multiset ℕ) = T_a.map (· - 1) + D_a := Multiset.sort_eq _ _
        have hpermA : (x :: rem).Perm (havelHakimiStep ((d + 1) :: rest_a)) := by
          rw [← Multiset.coe_eq_coe, hHa_coe, coe_cons_add, hrem_coe]; ac_rfl
        have hpermB : ((x + 2) :: rem).Perm (havelHakimiStep (d :: rest_s)) := by
          rw [← Multiset.coe_eq_coe, hHs_coe, coe_cons_add, hrem_coe, show x + 2 = u + 1 by omega]; ac_rfl
        have hHs_hd_le : (havelHakimiStep (d :: rest_s)).headD 0 ≤
            (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 1 := by
          cases h : havelHakimiStep (d :: rest_s) with
          | nil => simp
          | cons hs_hd tl =>
            have hmem_s : hs_hd ∈ havelHakimiStep (d :: rest_s) := by rw [h]; simp
            have hz : hs_hd ∈ ((x + 2) :: rem : List ℕ) := hpermB.mem_iff.mpr hmem_s
            rw [headD_cons]
            rcases List.mem_cons.mp hz with rfl | hrm
            · omega
            · have hm : hs_hd ∈ havelHakimiStep ((d + 1) :: rest_a) :=
                hpermA.mem_iff.mp (List.mem_cons_of_mem _ hrm)
              exact Nat.le_succ_of_le (sortedDesc_head_ge_all hHa_sorted hm)
        have hhd_le_d1 : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 ≤ d - 1 := by
          obtain ⟨z, tl, hz_eq⟩ :=
            List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
          have hz : z ∈ T_a.map (· - 1) + {u - 1} + D_a := by rw [← hHa_coe, hz_eq]; simp
          rw [hz_eq, headD_cons]
          rcases Multiset.mem_add.mp hz with h1 | hD
          · rcases Multiset.mem_add.mp h1 with hT | hu1
            · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
              have hw_mem : w ∈ rest_a := List.mem_of_mem_take (Multiset.mem_coe.mp hw)
              rcases List.mem_iff_getElem.mp hw_mem with ⟨kw, hkw, rfl⟩
              have := sortedDesc_antitone (sortedDesc_tail hha) (Nat.zero_le kw) hkw
              omega
            · rw [Multiset.mem_singleton] at hu1
              have := sortedDesc_antitone (sortedDesc_tail hha) (Nat.zero_le d) (by omega : d < rest_a.length)
              omega
          · have := hDa_le_u z hD
            have := sortedDesc_antitone (sortedDesc_tail hha) (Nat.zero_le d) (by omega : d < rest_a.length)
            omega
        have hcnt : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 2 ≤
            ((havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ).filter (x ≤ ·)).card := by
          rw [hHa_coe, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
            hTa_flt_le x le_rfl, Multiset.card_map, hTa_card]
          have huf : ({u - 1} : Multiset ℕ).filter (x ≤ ·) = {u - 1} := by
            rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
          rw [huf, Multiset.card_singleton]; omega
        have hcut := getD_of_count_ge_sortedDesc hHa_sorted (by rw [havelHakimiStep_length_cons]; omega) hcnt
        exact ⟨d, rest_a, rest_s, hd1, rfl, hs_cons, hs_sorted, hlen_rs, hpos_rs,
          hs_cons ▸ ⟨hHa_sorted, hHs_sorted, hHa_len, hHa_hd_lt_len, hHs_hd_le,
            Or.inr ⟨x, rem, by omega, hpermA, hpermB, hcut, by omega⟩⟩⟩
      · have hhd_eq_u : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 = u := by omega
        have hr0m1_eq : rest_a[0]'(by omega) - 1 = u := by
          have := sortedDesc_head_ge_all hHa_sorted hr0m1_mem; omega
        have hmem0 : rest_a[0]'(by omega) ∈ T_a := by
          have : rest_a[0]'(by omega) = (rest_a.take d)[0]'(by simp; omega) := by rw [List.getElem_take]
          rw [this]; exact List.getElem_mem _
        let T0 := T_a.erase (rest_a[0]'(by omega))
        have hTa_eq : T_a = T0 + {rest_a[0]'(by omega)} := by
          exact erase_add_singleton hmem0
        let R := T0.map (· - 1) + D_a
        let x := u - 1
        let y := u
        have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {x, y} := by
          rw [hHa_coe, hTa_eq, Multiset.map_add, Multiset.map_singleton, hr0m1_eq]
          simp only [R, x, y, coe_pair_add]; ac_rfl
        have hB : (havelHakimiStep (d :: rest_s) : Multiset ℕ) = R + {x + 1, y + 1} := by
          rw [hHs_coe, hTa_eq, Multiset.map_add, Multiset.map_singleton, hr0m1_eq]
          have h1 : x + 1 = u := Nat.sub_add_cancel hu_pos
          simp only [R, y, h1, coe_pair_add]; ac_rfl
        have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep (d :: rest_s)) := by
          refine inv_of_pair_shift hHa_sorted hHs_sorted hHa_len hHa_hd_lt_len R (by omega : x ≤ y) hA hB
            (fun _ => ?_) (fun _ _ => ?_)
          · rw [hHa_coe, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
              hTa_flt_le x le_rfl, Multiset.card_map, hTa_card]
            have huf : ({u - 1} : Multiset ℕ).filter (x ≤ ·) = {u - 1} := by
              rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
            rw [huf, Multiset.card_singleton]; omega
          · rw [hHa_coe, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
              hTa_flt_le x le_rfl, Multiset.card_map, hTa_card]
            have huf : ({u - 1} : Multiset ℕ).filter (x ≤ ·) = {u - 1} := by
              rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
            rw [huf, Multiset.card_singleton]; omega
        exact ⟨d, rest_a, rest_s, hd1, rfl, hs_cons, hs_sorted, hlen_rs, hpos_rs, hs_cons ▸ hinv_hh⟩
    · have hj0_lt_d : j0 < d := lt_of_le_of_ne hj0_le_d hj_eq_d
      let v := rest_a[j0]
      have hv_mem : v ∈ T_a := by
        have : v = (rest_a.take d)[j0]'(by simp; omega) := by rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      have hv_pos : 1 ≤ v := hHa_all_pos v hv_mem
      let T0 := T_a.erase v
      have hTa_eq : T_a = T0 + {v} := by exact erase_add_singleton hv_mem
      let T_s := T0 + {v + 1}
      let D_s := D_a + {u}
      have hTs_card : T_s.card = d := by
        have := congrArg Multiset.card hTa_eq
        simp only [Multiset.card_add, Multiset.card_singleton, hTa_card] at this
        simp [T_s, ← this]
      have hsplit_rs : (rest_s : Multiset ℕ) = T_s + D_s := by
        apply add_right_cancel (b := {v})
        calc (rest_s : Multiset ℕ) + {v} = (rest_a : Multiset ℕ) + {v + 1} :=
              multiset_set_single rest_a j0 hj0 (v + 1)
          _ = (T0 + {v + 1}) + (D_a + {u}) + {v} := by
              rw [hsplit_a1, hTa_eq]; ac_rfl
      have htop_s : ∀ p ∈ T_s, ∀ q ∈ D_s, q ≤ p := by
        intro p hp q hq
        have hq_le_u : q ≤ u := by
          rcases Multiset.mem_add.mp hq with hqD | hqu
          · exact hDa_le_u q hqD
          · rw [Multiset.mem_singleton] at hqu; omega
        rcases Multiset.mem_add.mp hp with hp0 | hp1
        · exact le_trans hq_le_u (hu_le_Ta p (by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0)))
        · rw [Multiset.mem_singleton] at hp1; have := hu_le_Ta v hv_mem; omega
      have hHs_eq := hh_eq_of_split (hs_cons ▸ hs_sorted |> sortedDesc_tail) hsplit_rs hTs_card htop_s
      let R := T0.map (· - 1) + D_a
      let x := u - 1
      let y := v - 1
      have hxy : x ≤ y := by have := hu_le_Ta v hv_mem; omega
      have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {x, y} := by
        rw [hHa_coe, hTa_eq, Multiset.map_add, Multiset.map_singleton]
        simp only [R, x, y, coe_pair_add]; ac_rfl
      have hB : (havelHakimiStep (d :: rest_s) : Multiset ℕ) = R + {x + 1, y + 1} := by
        have h1 : x + 1 = u := Nat.sub_add_cancel hu_pos
        have h2 : y + 1 = v := Nat.sub_add_cancel hv_pos
        have h3 : (v + 1) - 1 = v := by omega
        rw [hHs_eq, Multiset.sort_eq, Multiset.map_add, Multiset.map_singleton, h3]
        simp only [R, T_s, D_s, h1, h2, coe_pair_add]; ac_rfl
      have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep (d :: rest_s)) := by
        refine inv_of_pair_shift hHa_sorted hHs_sorted hHa_len hHa_hd_lt_len R hxy hA hB
          (fun _ => ?_) (fun _ hbeq => ?_)
        · rw [hHa_coe, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
            hTa_flt_le x le_rfl, Multiset.card_map, hTa_card]
          have huf : ({u - 1} : Multiset ℕ).filter (x ≤ ·) = {u - 1} := by
            rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
          rw [huf, Multiset.card_singleton]; omega
        · have hv_le : v ≤ d - 1 := by
            rw [hj_eq] at hgap
            change rest_a[j0] + 2 ≤ d + 1 at hgap
            omega
          have hy_eq_hd : y = (havelHakimiStep ((d + 1) :: rest_a)).headD 0 := by
            obtain ⟨z, tl, hz_eq⟩ := List.exists_cons_of_ne_nil
              (l := havelHakimiStep (d :: rest_s)) (fun h0 => by simp [h0] at hbeq)
            have hmemB : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 1 ∈ havelHakimiStep (d :: rest_s) := by
              rw [hz_eq] at hbeq ⊢
              rw [headD_cons] at hbeq
              rw [← hbeq]; simp
            have hz : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 1 ∈ R + {x + 1, y + 1} := by
              rwa [← Multiset.mem_coe, hB] at hmemB
            have hy_memA : y ∈ havelHakimiStep ((d + 1) :: rest_a) := by
              rw [← Multiset.mem_coe, hA]; simp [coe_pair_add]
            have hy_le_hd := sortedDesc_head_ge_all hHa_sorted hy_memA
            rcases Multiset.mem_add.mp hz with hR | h12
            · have hmA : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 1 ∈ havelHakimiStep ((d + 1) :: rest_a) := by
                rw [← Multiset.mem_coe, hA]; exact Multiset.mem_add.mpr (Or.inl hR)
              have := sortedDesc_head_ge_all hHa_sorted hmA; omega
            · simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at h12
              rcases h12 with h1 | h2
              · have := hxy; omega
              · omega
          rw [hHa_coe, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
            hTa_flt_le x le_rfl, Multiset.card_map, hTa_card]
          have huf : ({u - 1} : Multiset ℕ).filter (x ≤ ·) = {u - 1} := by
            rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
          rw [huf, Multiset.card_singleton]; omega
      exact ⟨d, rest_a, rest_s, hd1, rfl, hs_cons, hs_sorted, hlen_rs, hpos_rs, hs_cons ▸ hinv_hh⟩

/-- Step lemma for `inv ((d + 1) :: rest_a) b`: reduces to either `dom (H a) (H b)` (when `b[0] = d + 2`)
or `inv (H a) (H b)` (when `b[0] = d + 1`), along with HH validity conditions on `b`. -/
private lemma inv_succ_step {a b : List ℕ} {d : ℕ} {rest_a : List ℕ}
    (ha_eq : a = (d + 1) :: rest_a) (ha : ValidHH a) (hinv : inv a b) :
    ∃ rest_b,
      ((b = (d + 2) :: rest_b ∧ d + 2 ≤ rest_b.length ∧ (∀ x ∈ rest_b.take (d + 2), 1 ≤ x) ∧
          dom (havelHakimiStep a) (havelHakimiStep b)) ∨
       (b = (d + 1) :: rest_b ∧ d + 1 ≤ rest_b.length ∧ (∀ x ∈ rest_b.take (d + 1), 1 ≤ x) ∧
          inv (havelHakimiStep a) (havelHakimiStep b))) := by
  subst ha_eq
  rcases hinv with ⟨hsa, hsb, hlen2, hlt_len, hb_hd_le, hbr⟩
  have ha_rw := ha
  rw [ValidHH] at ha_rw
  have hlen_a : d + 1 ≤ rest_a.length := ha_rw.2.1
  have hpos_a : ∀ x ∈ rest_a.take (d + 1), 1 ≤ x := ha_rw.2.2.1
  have hha_hd : ((d + 1) :: rest_a).headD 0 = d + 1 := rfl
  have hlen_b : b.length = ((d + 1) :: rest_a).length := by
    rcases hbr with ⟨x, y, rem, _, hpa, hpb, _⟩ | ⟨x, rem, _, hpa, hpb, _⟩
    · rw [← hpb.length_eq, ← hpa.length_eq]; simp
    · rw [← hpb.length_eq, ← hpa.length_eq]; simp
  have hbd_ge : d + 1 ≤ b.headD 0 := by
    rcases hbr with ⟨x, y, rem, hxy, hpa, hpb, _⟩ | ⟨x, rem, _, hpa, hpb, _, hxd⟩
    · have hmem : d + 1 ∈ x :: y :: rem := hpa.symm.mem_iff.mp (by simp)
      rcases List.mem_cons.mp hmem with rfl | h2
      · have hm : d + 2 ∈ b := hpb.mem_iff.mp (by simp)
        have := sortedDesc_head_ge_all hsb hm; omega
      · rcases List.mem_cons.mp h2 with rfl | h3
        · have hm : d + 2 ∈ b := hpb.mem_iff.mp (by simp)
          have := sortedDesc_head_ge_all hsb hm; omega
        · have hm : d + 1 ∈ b :=
            hpb.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3))
          exact sortedDesc_head_ge_all hsb hm
    · have hmem : d + 1 ∈ x :: rem := hpa.symm.mem_iff.mp (by simp)
      rcases List.mem_cons.mp hmem with rfl | h2
      · omega
      · have hm : d + 1 ∈ b := hpb.mem_iff.mp (List.mem_cons_of_mem _ h2)
        exact sortedDesc_head_ge_all hsb hm
  have hb_ne : b ≠ [] := List.ne_nil_of_length_pos (by simp [hlen_b])
  obtain ⟨bd, rest_b, rfl⟩ := List.exists_cons_of_ne_nil hb_ne
  have hbd_le : bd ≤ d + 2 := hb_hd_le
  have hbd_ge' : d + 1 ≤ bd := hbd_ge
  let T_a : Multiset ℕ := ↑(rest_a.take (d + 1))
  let D_a : Multiset ℕ := ↑(rest_a.drop (d + 1))
  have hsplit_a : (rest_a : Multiset ℕ) = T_a + D_a :=
    list_take_drop_coe rest_a (d + 1)
  have hTa_card : T_a.card = d + 1 := by simp [T_a, List.length_take_of_le hlen_a]
  have htop_a : ∀ p ∈ T_a, ∀ q ∈ D_a, q ≤ p := by
    intro p hp q hq
    rcases List.mem_iff_getElem.mp hp with ⟨rp, hrp, rfl⟩
    rcases List.mem_iff_getElem.mp hq with ⟨rq, hrq, rfl⟩
    have hrp1 : rp < d + 1 := lt_of_lt_of_le hrp (List.length_take_le _ _)
    have hrq1 : d + 1 + rq < rest_a.length := by rw [List.length_drop] at hrq; omega
    simp only [List.getElem_take, List.getElem_drop]
    exact sortedDesc_antitone (sortedDesc_tail hsa) (by omega) hrq1
  have hHa_eq := hh_eq_of_split (sortedDesc_tail hsa) hsplit_a hTa_card htop_a
  have hHa_coe : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = T_a.map (· - 1) + D_a := by
    rw [hHa_eq, Multiset.sort_eq]
  have hHa_sorted : SortedDesc (havelHakimiStep ((d + 1) :: rest_a)) := sortedDesc_havelHakimiStep _
  have hHb_sorted : SortedDesc (havelHakimiStep (bd :: rest_b)) := sortedDesc_havelHakimiStep _
  have hd1_lt_ra : d + 1 < rest_a.length := by rw [List.length_cons] at hlt_len; simp [hha_hd] at hlt_len; omega
  let t := rest_a[d + 1]
  have ht_mem_D : t ∈ D_a := by
    have : t = (rest_a.drop (d + 1))[0]'(by rw [List.length_drop]; omega) := by rw [List.getElem_drop]
    rw [this]; exact List.getElem_mem _
  have hD_le_t : ∀ q ∈ D_a, q ≤ t := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨r, hr, rfl⟩
    rw [List.getElem_drop]
    exact sortedDesc_antitone (sortedDesc_tail hsa) (by omega) (by rw [List.length_drop] at hr; omega)
  by_cases hbd_top : bd = d + 2
  · subst hbd_top
    have hlen_rb : d + 2 ≤ rest_b.length := by
      rw [List.length_cons] at hlen_b hlt_len
      simp only [List.length_cons] at hlen_b
      simp only [hha_hd] at hlt_len
      omega
    rcases hbr with ⟨x, y, rem, hxy, hpa, hpb, hcut⟩ | ⟨x, rem, _, hpa, hpb, _, hxd⟩
    · have hcut' := hcut (by simp [hha_hd])
      simp only [hha_hd] at hcut'
      have ⟨hy_eq, hx_le⟩ : y = d + 1 ∧ x ≤ ((d + 1) :: rest_a).getD (d + 2) 0 := by
        rcases hcut' with ⟨h1, _⟩ | ⟨_, h2, h3⟩
        · simp only [List.headD_cons] at h1; omega
        · exact ⟨h2, h3⟩
      subst hy_eq
      have hperm_ra : (x :: rem).Perm rest_a := by
        have : ((d + 1) :: x :: rem).Perm ((d + 1) :: rest_a) :=
          (List.Perm.swap x (d + 1) rem).trans hpa
        exact (List.perm_cons (d + 1)).mp this
      have hperm_rb : ((x + 1) :: rem).Perm rest_b := by
        have : ((d + 2) :: (x + 1) :: rem).Perm ((d + 2) :: rest_b) :=
          (List.Perm.swap (x + 1) (d + 2) rem).trans hpb
        exact (List.perm_cons (d + 2)).mp this
      have hspl_rb : (rest_b : Multiset ℕ) + {x} = (rest_a : Multiset ℕ) + {x + 1} := by
        rw [← Multiset.coe_eq_coe] at hperm_ra hperm_rb
        rw [← hperm_ra, ← hperm_rb]; simp only [coe_cons_add]; ac_rfl
      have hx_le_t : x ≤ t := by
        have h1 := getD_eq_getElem (l := ((d + 1) :: rest_a)) (i := d + 2) (by simp; omega)
        simpa [t] using h1 ▸ hx_le
      have hpos_rb : ∀ w ∈ rest_b.take (d + 2), 1 ≤ w := by
        refine all_pos_take_of_filter_card (sortedDesc_tail hsb) (d + 2) hlen_rb ?_
        have heq_f := congrArg (fun M : Multiset ℕ => (M.filter (1 ≤ ·)).card) hspl_rb
        simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at heq_f
        by_cases hx0 : x = 0
        · have hc_ra := filter_pos_card_take (d + 1) hlen_a hpos_a
          split_ifs at heq_f <;>
            simp only [Multiset.card_singleton, multiset_empty_card] at heq_f <;> omega
        · have hx_ge1 : 1 ≤ x := by omega
          have hpos_d2 : ∀ w ∈ rest_a.take (d + 2), 1 ≤ w := by
            intro w hw
            rcases List.mem_iff_getElem.mp hw with ⟨r, hr, rfl⟩
            have hr1 : r < d + 2 := lt_of_lt_of_le hr (List.length_take_le _ _)
            rw [List.getElem_take]
            by_cases hrd : r < d + 1
            · exact hpos_a _ (List.mem_iff_getElem.mpr
                ⟨r, by simp [hrd, hlen_a], List.getElem_take⟩)
            · have hreq : r = d + 1 := by omega
              subst hreq; omega
          have hc2 := filter_pos_card_take (d + 2) (by omega) hpos_d2
          split_ifs at heq_f <;>
            simp only [Multiset.card_singleton, multiset_empty_card] at heq_f <;> omega
      have hdom_hh : dom (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 2) :: rest_b)) := by
        by_cases hxt : x < t
        · have hx_mem_D : x ∈ D_a.erase t := by
            rw [Multiset.mem_erase_of_ne (ne_of_lt hxt)]
            have hx_all : x ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
            rw [hsplit_a] at hx_all
            rcases Multiset.mem_add.mp hx_all with hxT | hxD
            · exact False.elim (Nat.not_lt_of_ge (htop_a x hxT t ht_mem_D) hxt)
            · exact hxD
          let D0 := (D_a.erase t).erase x
          have hDa_eq : D_a = D0 + {t, x} := by
            exact erase_erase_add_pair ht_mem_D hx_mem_D
          let T_b := T_a + {t}
          let D_b := D0 + {x + 1}
          have hTb_card : T_b.card = d + 2 := by simp [T_b, hTa_card]
          have hsplit_b : (rest_b : Multiset ℕ) = T_b + D_b := by
            apply add_right_cancel (b := {x})
            rw [hspl_rb, hsplit_a, hDa_eq]
            simp only [T_b, D_b, coe_pair_add]; ac_rfl
          have htop_b : ∀ p ∈ T_b, ∀ q ∈ D_b, q ≤ p := by
            intro p hp q hq
            have hq_le_t : q ≤ t := by
              rcases Multiset.mem_add.mp hq with hq0 | hqx
              · exact hD_le_t q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))
              · rw [Multiset.mem_singleton] at hqx; omega
            rcases Multiset.mem_add.mp hp with hpT | hpt
            · exact le_trans hq_le_t (htop_a p hpT t ht_mem_D)
            · rw [Multiset.mem_singleton] at hpt; omega
          have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_b hTb_card htop_b
          let R := T_a.map (· - 1) + D0
          have hM1 : T_a.map (· - 1) + D_a = R + {t, x} := by
            rw [hDa_eq]; simp only [R, coe_pair_add]; ac_rfl
          have hM2 : T_b.map (· - 1) + D_b = R + {t - 1, x + 1} := by
            simp only [T_b, D_b, Multiset.map_add, Multiset.map_singleton, R, coe_pair_add]; ac_rfl
          rw [hHa_eq, hHb_eq, hM1, hM2]
          exact dom_transfer_elem R (by omega : 1 ≤ x + 1) hxt
        · have hxt_eq : x = t := le_antisymm hx_le_t (Nat.le_of_not_gt hxt)
          let D0 := D_a.erase t
          have hDa_eq : D_a = D0 + {t} := by exact erase_add_singleton ht_mem_D
          let T_b := T_a + {t + 1}
          have hTb_card : T_b.card = d + 2 := by simp [T_b, hTa_card]
          have hsplit_b : (rest_b : Multiset ℕ) = T_b + D0 := by
            apply add_right_cancel (b := {x})
            rw [hspl_rb, hsplit_a, hDa_eq, hxt_eq]; simp only [T_b]; ac_rfl
          have htop_b : ∀ p ∈ T_b, ∀ q ∈ D0, q ≤ p := by
            intro p hp q hq
            have hq_le : q ≤ t := hD_le_t q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq))
            rcases Multiset.mem_add.mp hp with hpT | hpx
            · exact le_trans hq_le (htop_a p hpT t ht_mem_D)
            · rw [Multiset.mem_singleton] at hpx; omega
          have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_b hTb_card htop_b
          have hM : T_b.map (· - 1) + D0 = T_a.map (· - 1) + D_a := by
            have h1 : t + 1 - 1 = t := by omega
            have h2 : 1 + t - 1 = t := by omega
            simp only [T_b, Multiset.map_add, Multiset.map_singleton, h1, h2, hDa_eq]; ac_rfl
          rw [hHa_eq, hHb_eq, hM]
          exact dom_refl _
      exact ⟨rest_b, Or.inl ⟨rfl, hlen_rb, hpos_rb, hdom_hh⟩⟩
    · exfalso
      have hmem : d + 2 ∈ ((x + 2) :: rem : List ℕ) := hpb.symm.mem_iff.mp (by simp)
      rcases List.mem_cons.mp hmem with heq | hrm
      · omega
      · have hm : d + 2 ∈ ((d + 1) :: rest_a) :=
          hpa.mem_iff.mp (List.mem_cons_of_mem _ hrm)
        have := sortedDesc_head_ge_all hsa hm; omega
  · have hbd_eq : bd = d + 1 := by omega
    subst hbd_eq
    have hlen_rb : d + 1 ≤ rest_b.length := by
      rw [List.length_cons, List.length_cons] at hlen_b; omega
    have hHa_len : 2 ≤ (havelHakimiStep ((d + 1) :: rest_a)).length := by
      rw [havelHakimiStep_length_cons]; rw [List.length_cons] at hlt_len; simp [hha_hd] at hlt_len; omega
    let u := rest_a[d]'(by omega)
    have hu_pos : 1 ≤ u := hpos_a u (by
      have : u = (rest_a.take (d + 1))[d]'(by simp; omega) := by rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _)
    have hu_mem_T : u ∈ T_a := by
      have : u = (rest_a.take (d + 1))[d]'(by simp; omega) := by rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    have htu : t ≤ u := sortedDesc_antitone (sortedDesc_tail hsa) (by omega) hd1_lt_ra
    have hu_le_T : ∀ p ∈ T_a, u ≤ p := by
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨r, hr, rfl⟩
      have hr1 : r < d + 1 := lt_of_lt_of_le hr (List.length_take_le _ _)
      rw [List.getElem_take]
      exact sortedDesc_antitone (sortedDesc_tail hsa) (by omega) hlen_a
    have hpos_T : ∀ p ∈ T_a, 1 ≤ p := fun p hp => le_trans hu_pos (hu_le_T p hp)
    have hTa_flt_le : ∀ v : ℕ, v ≤ u - 1 →
        (T_a.map (· - 1)).filter (v ≤ ·) = T_a.map (· - 1) := by
      intro v hv
      rw [Multiset.filter_eq_self]
      intro w hw; rcases Multiset.mem_map.mp hw with ⟨p, hp, rfl⟩
      have := hu_le_T p hp; omega
    rcases hbr with ⟨x, y, rem, hxy, hpa, hpb, hcut⟩ | ⟨x, rem, _, hpa, hpb, hx_le, hx2_le⟩
    · have hy1_le : y + 1 ≤ d + 1 := by
        have hm : y + 1 ∈ ((d + 1) :: rest_b) :=
          hpb.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
        exact sortedDesc_head_ge_all hsb hm
      have hd_in_rem : d + 1 ∈ rem := by
        have h1 : d + 1 ∈ x :: y :: rem := hpa.symm.mem_iff.mp (by simp)
        rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · rcases List.mem_cons.mp h2 with rfl | h3 <;> [omega; exact h3]
      let rem' := rem.erase (d + 1)
      have hperm_ra : (x :: y :: rem').Perm rest_a := by
        rw [← Multiset.coe_eq_coe] at hpa ⊢
        have hrem_e : (rem : Multiset ℕ) = (rem' : Multiset ℕ) + {d + 1} := by
          dsimp [rem']
          rw [← Multiset.coe_erase, ← erase_add_singleton (Multiset.mem_coe.mpr hd_in_rem)]
        apply add_right_cancel (b := ({d + 1} : Multiset ℕ))
        calc ((x :: y :: rem' : List ℕ) : Multiset ℕ) + {d + 1}
            = ((x :: y :: rem : List ℕ) : Multiset ℕ) := by simp only [coe_cons_add, hrem_e]; ac_rfl
          _ = (((d + 1) :: rest_a : List ℕ) : Multiset ℕ) := hpa
          _ = (rest_a : Multiset ℕ) + {d + 1} := by simp only [coe_cons_add]; ac_rfl
      have hperm_rb : ((x + 1) :: (y + 1) :: rem').Perm rest_b := by
        
        rw [← Multiset.coe_eq_coe] at hpb ⊢
        have hrem_e : (rem : Multiset ℕ) = (rem' : Multiset ℕ) + {d + 1} := by
          dsimp [rem']
          rw [← Multiset.coe_erase, ← erase_add_singleton (Multiset.mem_coe.mpr hd_in_rem)]
        apply add_right_cancel (b := ({d + 1} : Multiset ℕ))
        calc (((x + 1) :: (y + 1) :: rem' : List ℕ) : Multiset ℕ) + {d + 1}
            = (((x + 1) :: (y + 1) :: rem : List ℕ) : Multiset ℕ) := by simp only [coe_cons_add, hrem_e]; ac_rfl
          _ = (((d + 1) :: rest_b : List ℕ) : Multiset ℕ) := hpb
          _ = (rest_b : Multiset ℕ) + {d + 1} := by simp only [coe_cons_add]; ac_rfl
      have hspl_rb : (rest_b : Multiset ℕ) + {x, y} = (rest_a : Multiset ℕ) + {x + 1, y + 1} := by
        rw [← Multiset.coe_eq_coe] at hperm_ra hperm_rb
        rw [← hperm_ra, ← hperm_rb]; simp only [coe_cons_add, coe_pair_add]; ac_rfl
      have hpos_rb : ∀ w ∈ rest_b.take (d + 1), 1 ≤ w := by
        refine all_pos_take_of_filter_card (sortedDesc_tail hsb) (d + 1) hlen_rb ?_
        have hc_ra := filter_pos_card_take (d + 1) hlen_a hpos_a
        have heq_f := congrArg (fun M : Multiset ℕ => (M.filter (1 ≤ ·)).card) hspl_rb
        simp only [coe_pair_add, Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at heq_f
        split_ifs at heq_f <;>
          simp only [Multiset.card_singleton, multiset_empty_card] at heq_f <;> omega
      have hx_le_u : x ≤ u := by
        have hcut' := hcut (by simp [hha_hd])
        simp only [hha_hd] at hcut'
        rcases hcut' with ⟨_, hx⟩ | ⟨hbad, _⟩
        · have h1 := getD_eq_getElem (l := ((d + 1) :: rest_a)) (i := d + 1) (by simp; omega)
          simpa [u] using h1 ▸ hx
        · omega
      have hHa_hd_lt_len : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 1 <
          (havelHakimiStep ((d + 1) :: rest_a)).length := by
        rw [havelHakimiStep_length_cons]
        obtain ⟨hd_a, tl, h_eq⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
        have hmem : hd_a ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
        rw [h_eq, headD_cons]
        have hle_d1 : hd_a ≤ d + 1 := by
          rcases Multiset.mem_add.mp hmem with hT | hD
          · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
            have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
          · exact sortedDesc_head_ge hsa (List.mem_of_mem_drop (Multiset.mem_coe.mp hD))
        by_cases heq : hd_a = d + 1
        · have hdt : t = d + 1 := by
            rcases Multiset.mem_add.mp hmem with hT | hD
            · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
              have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
            · have := hD_le_t hd_a hD; have : t ≤ d + 1 := sortedDesc_head_ge hsa (List.getElem_mem _); omega
          have hx_all : x ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
          rw [hsplit_a] at hx_all
          have hx_D : x ∈ D_a.erase t := by
            rw [Multiset.mem_erase_of_ne (by omega : x ≠ t)]
            rcases Multiset.mem_add.mp hx_all with hxT | hxD
            · exact False.elim (by have := hu_le_T x hxT; omega)
            · exact hxD
          have hDc : 2 ≤ D_a.card := by
            have h1 := erase_add_singleton ht_mem_D
            have h2 : 0 < (D_a.erase t).card := Multiset.card_pos.mpr (by intro h0; rw [h0] at hx_D; simp at hx_D)
            rw [h1, Multiset.card_add, Multiset.card_singleton]; omega
          have := congrArg Multiset.card hsplit_a
          simp only [Multiset.coe_card, Multiset.card_add, hTa_card] at this
          omega
        · omega
      let hd_a := (havelHakimiStep ((d + 1) :: rest_a)).headD 0
      have hhd_le_d1 : hd_a ≤ d + 1 := by
        obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
        have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
        dsimp only [hd_a]; rw [h_eq, headD_cons]
        rcases Multiset.mem_add.mp hz with hT | hD
        · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
          have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
        · exact sortedDesc_head_ge hsa (List.mem_of_mem_drop (Multiset.mem_coe.mp hD))
      by_cases hy_u : y + 1 ≤ u
      · have hx_in_D : x ∈ D_a := by
          have hx_all : x ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
          rw [hsplit_a] at hx_all
          rcases Multiset.mem_add.mp hx_all with hxT | hxD
          · exact False.elim (by have := hu_le_T x hxT; omega)
          · exact hxD
        have hy_in_D : y ∈ D_a.erase x := by
          have hxy_all : ({x, y} : Multiset ℕ) ≤ (rest_a : Multiset ℕ) := by
            rw [← Multiset.coe_eq_coe.mpr hperm_ra, coe_cons_add, coe_cons_add, coe_pair_add, ← add_assoc]
            exact le_self_add
          rw [hsplit_a] at hxy_all
          by_cases hxyeq : x = y
          · subst hxyeq
            have hc := Multiset.count_le_of_le x hxy_all
            have hcT : Multiset.count x T_a = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hu_le_T x hm; omega)
            rw [Multiset.count_add, hcT, zero_add] at hc
            rw [← Multiset.count_pos, Multiset.count_erase_self]
            simp only [coe_pair_add, Multiset.count_add, Multiset.count_singleton_self] at hc
            omega
          · rw [Multiset.mem_erase_of_ne (Ne.symm hxyeq)]
            have hy_all : y ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
            rw [hsplit_a] at hy_all
            rcases Multiset.mem_add.mp hy_all with hyT | hyD
            · exact False.elim (by have := hu_le_T y hyT; omega)
            · exact hyD
        let D0 := (D_a.erase x).erase y
        have hDa_eq : D_a = D0 + {x, y} := by
          exact erase_erase_add_pair hx_in_D hy_in_D
        let D_b := D0 + {x + 1, y + 1}
        have hsplit_rb : (rest_b : Multiset ℕ) = T_a + D_b := by
          apply add_right_cancel (b := {x, y})
          rw [hspl_rb, hsplit_a, hDa_eq]; simp only [D_b, coe_pair_add]; ac_rfl
        have htop_b : ∀ p ∈ T_a, ∀ q ∈ D_b, q ≤ p := by
          intro p hp q hq
          have hpu := hu_le_T p hp
          rcases Multiset.mem_add.mp hq with hq0 | hq12
          · exact htop_a p hp q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))
          · simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at hq12
            rcases hq12 with rfl | rfl <;> omega
        have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_rb hTa_card htop_b
        let R := T_a.map (· - 1) + D0
        have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {x, y} := by
          rw [hHa_coe, hDa_eq]; simp only [R, coe_pair_add]; ac_rfl
        have hB : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) = R + {x + 1, y + 1} := by
          rw [hHb_eq, Multiset.sort_eq]; simp only [R, D_b, coe_pair_add]; ac_rfl
        have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_b)) := by
          refine inv_of_pair_shift hHa_sorted hHb_sorted hHa_len hHa_hd_lt_len R hxy hA hB
            (fun _ => ?_) (fun _ _ => ?_)
          · rw [hHa_coe, Multiset.filter_add, Multiset.card_add, hTa_flt_le x (by omega),
              Multiset.card_map, hTa_card]
            by_cases hhd_d1 : hd_a = d + 1
            · have hxt : x ≤ t := hD_le_t x hx_in_D
              have hDf : 1 ≤ (D_a.filter (x ≤ ·)).card := Multiset.card_pos.mpr (by
                intro h0; have hm : t ∈ D_a.filter (x ≤ ·) := Multiset.mem_filter.mpr ⟨ht_mem_D, hxt⟩
                rw [h0] at hm; simp at hm)
              omega
            · omega
          · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
              hTa_flt_le x (by omega), Multiset.card_map, hTa_card]
            have hxf : ({x, y} : Multiset ℕ).filter (x ≤ ·) = {x, y} := by
              rw [Multiset.filter_eq_self]; intro w hw
              simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> omega
            rw [hxf, Multiset.card_pair]; omega
        exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb, hinv_hh⟩⟩
      · have hu_le_y : u ≤ y := Nat.le_of_not_gt hy_u
        have hy_in_T : y ∈ T_a := by
          have hy_all : y ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
          rw [hsplit_a] at hy_all
          rcases Multiset.mem_add.mp hy_all with hyT | hyD
          · exact hyT
          · have := hD_le_t y hyD; have hyu : y = u := by omega
            subst hyu; exact hu_mem_T
        let T0 := T_a.erase y
        have hTa_eq : T_a = T0 + {y} := by exact erase_add_singleton hy_in_T
        by_cases hx_lt_u : x + 1 ≤ u
        · have hx_in_D : x ∈ D_a := by
            have hx_all : x ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
            rw [hsplit_a] at hx_all
            rcases Multiset.mem_add.mp hx_all with hxT | hxD
            · exact False.elim (by have := hu_le_T x hxT; omega)
            · exact hxD
          let D0 := D_a.erase x
          have hDa_eq : D_a = D0 + {x} := by exact erase_add_singleton hx_in_D
          let T_b := T0 + {y + 1}
          let D_b := D0 + {x + 1}
          have hTb_card : T_b.card = d + 1 := by
            have := congrArg Multiset.card hTa_eq
            simp only [Multiset.card_add, Multiset.card_singleton, hTa_card] at this
            simp [T_b, ← this]
          have hsplit_rb : (rest_b : Multiset ℕ) = T_b + D_b := by
            apply add_right_cancel (b := {x, y})
            rw [hspl_rb, hsplit_a, hTa_eq, hDa_eq]; simp only [T_b, D_b, coe_pair_add]; ac_rfl
          have htop_b : ∀ p ∈ T_b, ∀ q ∈ D_b, q ≤ p := by
            intro p hp q hq
            have hq_le_u : q ≤ u := by
              rcases Multiset.mem_add.mp hq with hq0 | hqx
              · exact le_trans (hD_le_t q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))) htu
              · rw [Multiset.mem_singleton] at hqx; omega
            rcases Multiset.mem_add.mp hp with hp0 | hpy
            · exact le_trans hq_le_u (hu_le_T p (by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0)))
            · rw [Multiset.mem_singleton] at hpy; omega
          have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_rb hTb_card htop_b
          have hy_pos : 1 ≤ y := hpos_T y hy_in_T
          let p' := x
          let q' := y - 1
          let R := T0.map (· - 1) + D0
          have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {p', q'} := by
            rw [hHa_coe, hTa_eq, hDa_eq, Multiset.map_add, Multiset.map_singleton]
            simp only [R, p', q', coe_pair_add]; ac_rfl
          have hB : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) = R + {p' + 1, q' + 1} := by
            have hq1 : q' + 1 = y := Nat.sub_add_cancel hy_pos
            have hy1 : y + 1 - 1 = y := by omega
            have hy1' : 1 + y - 1 = y := by omega
            rw [hHb_eq, Multiset.sort_eq, Multiset.map_add, Multiset.map_singleton]
            simp only [T_b, D_b, R, p', coe_pair_add, hy1, hy1', hq1]; ac_rfl
          have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_b)) := by
            refine inv_of_pair_shift hHa_sorted hHb_sorted hHa_len hHa_hd_lt_len R (by omega : p' ≤ q') hA hB
              (fun _ => ?_) (fun _ hbeq => ?_)
            · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le p' (by omega), Multiset.card_map, hTa_card]
              have hxf : ({x} : Multiset ℕ).filter (p' ≤ ·) = {x} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
              rw [hxf, Multiset.card_singleton]; omega
            · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le p' (by omega), Multiset.card_map, hTa_card]
              have hxf : ({x} : Multiset ℕ).filter (p' ≤ ·) = {x} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
              rw [hxf, Multiset.card_singleton]
              have hy_le_d : y ≤ d := by omega
              have hhd_lt_d1 : hd_a < d + 1 := by
                by_contra hge
                have hhd_eq : hd_a = d + 1 := by omega
                obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
                  (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
                have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
                have hz_eq : z = d + 1 := by dsimp only [hd_a] at hhd_eq; rw [h_eq, headD_cons] at hhd_eq; exact hhd_eq
                rcases Multiset.mem_add.mp hz with hT | hD
                · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
                  have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
                · have h1 := hD_le_t z hD; have h2 : t ≤ d + 1 := sortedDesc_head_ge hsa (List.getElem_mem _); omega
              omega
          exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb, hinv_hh⟩⟩
        · have hx_eq_u : x = u := by omega
          subst hx_eq_u
          by_cases hu_in_T0 : u ∈ T0
          · let T00 := T0.erase u
            have hTa_eq2 : T_a = T00 + {u, y} := by
              rw [hTa_eq, ← Multiset.cons_erase hu_in_T0]
              simp only [T00, coe_pair_add, ← Multiset.singleton_add]; ac_rfl
            let T_b := T00 + {u + 1, y + 1}
            have hTb_card : T_b.card = d + 1 := by
              have := congrArg Multiset.card hTa_eq2
              simp only [Multiset.card_add, Multiset.card_pair, hTa_card] at this
              simp [T_b, ← this]
            have hsplit_rb : (rest_b : Multiset ℕ) = T_b + D_a := by
              apply add_right_cancel (b := {u, y})
              rw [hspl_rb, hsplit_a, hTa_eq2]; simp only [T_b, coe_pair_add]; ac_rfl
            have htop_b : ∀ p ∈ T_b, ∀ q ∈ D_a, q ≤ p := by
              intro p hp q hq
              have hq_le : q ≤ u := le_trans (hD_le_t q hq) htu
              rcases Multiset.mem_add.mp hp with hp0 | hp12
              · exact htop_a p (by rw [hTa_eq2]; exact Multiset.mem_add.mpr (Or.inl hp0)) q hq
              · simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at hp12
                rcases hp12 with rfl | rfl <;> omega
            have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_rb hTb_card htop_b
            have hy_pos : 1 ≤ y := hpos_T y hy_in_T
            let p' := u - 1
            let q' := y - 1
            let R := T00.map (· - 1) + D_a
            have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {p', q'} := by
              rw [hHa_coe, hTa_eq2, Multiset.map_add, map_pair_eq]
              simp only [R, p', q', coe_pair_add]; ac_rfl
            have hB : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) = R + {p' + 1, q' + 1} := by
              have h1 : p' + 1 = u := Nat.sub_add_cancel hu_pos
              have h2 : q' + 1 = y := Nat.sub_add_cancel hy_pos
              have hu1 : u + 1 - 1 = u := by omega
              have hu1' : 1 + u - 1 = u := by omega
              have hy1 : y + 1 - 1 = y := by omega
              have hy1' : 1 + y - 1 = y := by omega
              rw [hHb_eq, Multiset.sort_eq, Multiset.map_add, map_pair_eq]
              simp only [T_b, R, hu1, hu1', hy1, hy1', h1, h2, coe_pair_add]; ac_rfl
            have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_b)) := by
              refine inv_of_pair_shift hHa_sorted hHb_sorted hHa_len hHa_hd_lt_len R (by omega : p' ≤ q') hA hB
                (fun _ => ?_) (fun _ hbeq => ?_)
              · rw [hHa_coe, Multiset.filter_add, Multiset.card_add, hTa_flt_le p' le_rfl,
                  Multiset.card_map, hTa_card]
                by_cases hhd_d1 : hd_a = d + 1
                · exfalso
                  obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
                    (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
                  have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
                  have hz_eq : z = d + 1 := by dsimp only [hd_a] at hhd_d1; rw [h_eq, headD_cons] at hhd_d1; exact hhd_d1
                  rcases Multiset.mem_add.mp hz with hT | hD
                  · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
                    have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
                  · have h1 := hD_le_t z hD; omega
                · omega
              · rw [hHa_coe, Multiset.filter_add, Multiset.card_add, hTa_flt_le p' le_rfl,
                  Multiset.card_map, hTa_card]
                have hu_le_d : u ≤ d := by omega
                have hhd_lt_d : hd_a < d := by
                  by_contra hge
                  have hmB : hd_a + 1 ∈ R + {p' + 1, q' + 1} := by
                    obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
                      (l := havelHakimiStep ((d + 1) :: rest_b)) (fun h0 => by simp [h0] at hbeq)
                    have hmz : hd_a + 1 ∈ havelHakimiStep ((d + 1) :: rest_b) := by
                      rw [h_eq] at hbeq ⊢; rw [headD_cons] at hbeq; rw [← hbeq]; simp
                    rwa [← Multiset.mem_coe, hB] at hmz
                  rcases Multiset.mem_add.mp hmB with hR | h12
                  · have hmA : hd_a + 1 ∈ havelHakimiStep ((d + 1) :: rest_a) := by
                      rw [← Multiset.mem_coe, hA]; exact Multiset.mem_add.mpr (Or.inl hR)
                    have := sortedDesc_head_ge_all hHa_sorted hmA; omega
                  · simp only [coe_pair_add, Multiset.mem_add, Multiset.mem_singleton] at h12
                    rcases h12 with h1 | h2 <;> omega
                omega
            exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb, hinv_hh⟩⟩
          · have hy_eq_u : y = u := by
              by_contra hne
              have hupos : 0 < Multiset.count u T0 := by
                have h1 := Multiset.count_pos.mpr hu_mem_T
                rw [hTa_eq, Multiset.count_add, Multiset.count_singleton, if_neg (Ne.symm hne)] at h1
                omega
              exact hu_in_T0 (Multiset.count_pos.mp hupos)
            subst hy_eq_u
            have hu_in_D : u ∈ D_a := by
              have h2 : ({u, u} : Multiset ℕ) ≤ (rest_a : Multiset ℕ) := by
                rw [← Multiset.coe_eq_coe.mpr hperm_ra, coe_cons_add, coe_cons_add, coe_pair_add, ← add_assoc]
                exact le_self_add
              have hc := Multiset.count_le_of_le u h2
              rw [hsplit_a, Multiset.count_add] at hc
              have hcT : Multiset.count u T_a = 1 := by
                have h1 : Multiset.count u T0 = 0 := Multiset.count_eq_zero.mpr hu_in_T0
                rw [hTa_eq, Multiset.count_add, Multiset.count_singleton_self, h1]
              rw [hcT] at hc
              rw [← Multiset.count_pos]
              simp only [coe_pair_add, Multiset.count_add, Multiset.count_singleton_self] at hc
              omega
            let D0 := D_a.erase u
            have hDa_eq : D_a = D0 + {u} := by exact erase_add_singleton hu_in_D
            let T_b := T0 + {u + 1}
            let D_b := D0 + {u + 1}
            have hTb_card : T_b.card = d + 1 := by
              have := congrArg Multiset.card hTa_eq
              simp only [Multiset.card_add, Multiset.card_singleton, hTa_card] at this
              simp [T_b, ← this]
            have hsplit_rb : (rest_b : Multiset ℕ) = T_b + D_b := by
              apply add_right_cancel (b := {u, u})
              rw [hspl_rb, hsplit_a, hTa_eq, hDa_eq]; simp only [T_b, D_b, coe_pair_add]; ac_rfl
            have htop_b : ∀ p ∈ T_b, ∀ q ∈ D_b, q ≤ p := by
              intro p hp q hq
              have hq_le : q ≤ u + 1 := by
                rcases Multiset.mem_add.mp hq with hq0 | hqu
                · exact le_trans (le_trans (hD_le_t q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))) htu) (Nat.le_succ u)
                · rw [Multiset.mem_singleton] at hqu; omega
              rcases Multiset.mem_add.mp hp with hp0 | hpu
              · have hpT : p ∈ T_a := by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0)
                have hne : p ≠ u := fun h => hu_in_T0 (h ▸ hp0)
                have := hu_le_T p hpT; omega
              · rw [Multiset.mem_singleton] at hpu; omega
            have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_rb hTb_card htop_b
            let p' := u - 1
            let q' := u
            let R := T0.map (· - 1) + D0
            have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {p', q'} := by
              rw [hHa_coe, hTa_eq, hDa_eq, Multiset.map_add, Multiset.map_singleton]
              simp only [R, p', q', coe_pair_add]; ac_rfl
            have hB : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) = R + {p' + 1, q' + 1} := by
              have h1 : p' + 1 = u := Nat.sub_add_cancel hu_pos
              have hu1 : u + 1 - 1 = u := by omega
              have hu1' : 1 + u - 1 = u := by omega
              rw [hHb_eq, Multiset.sort_eq, Multiset.map_add, Multiset.map_singleton]
              simp only [T_b, D_b, R, hu1, hu1', h1, q', coe_pair_add]; ac_rfl
            have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_b)) := by
              refine inv_of_pair_shift hHa_sorted hHb_sorted hHa_len hHa_hd_lt_len R (by omega : p' ≤ q') hA hB
                (fun _ => ?_) (fun _ hbeq => ?_)
              · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                  hTa_flt_le p' le_rfl, Multiset.card_map, hTa_card]
                have huf : ({u} : Multiset ℕ).filter (p' ≤ ·) = {u} := by
                  rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
                rw [huf, Multiset.card_singleton]; omega
              · have hu_memB : u + 1 ∈ ((d + 1) :: rest_b : List ℕ) :=
                  hpb.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
                have hu_le_d : u ≤ d := by
                  have := sortedDesc_head_ge_all hsb hu_memB; omega
                have hhd_le_d : hd_a ≤ d := by
                  obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
                    (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
                  have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
                  dsimp only [hd_a]; rw [h_eq, headD_cons]
                  rcases Multiset.mem_add.mp hz with hT | hD
                  · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
                    have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
                  · have := hD_le_t z hD; omega
                rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                  hTa_flt_le p' le_rfl, Multiset.card_map, hTa_card]
                have huf : ({u} : Multiset ℕ).filter (p' ≤ ·) = {u} := by
                  rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
                rw [huf, Multiset.card_singleton]; omega
            exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb, hinv_hh⟩⟩
    · -- Branch 2 on `a` -> `b` (`+2` on `x ≤ t`, `x + 2 ≤ d + 1`)
      have hd_in_rem : d + 1 ∈ rem := by
        have h1 : d + 1 ∈ x :: rem := hpa.symm.mem_iff.mp (by simp)
        rcases List.mem_cons.mp h1 with rfl | h2 <;> [omega; exact h2]
      let rem' := rem.erase (d + 1)
      have hperm_ra : (x :: rem').Perm rest_a := by
        rw [← Multiset.coe_eq_coe] at hpa ⊢
        have hrem_e : (rem : Multiset ℕ) = (rem' : Multiset ℕ) + {d + 1} := by
          dsimp [rem']
          rw [← Multiset.coe_erase, ← erase_add_singleton (Multiset.mem_coe.mpr hd_in_rem)]
        apply add_right_cancel (b := ({d + 1} : Multiset ℕ))
        calc ((x :: rem' : List ℕ) : Multiset ℕ) + {d + 1}
            = ((x :: rem : List ℕ) : Multiset ℕ) := by simp only [coe_cons_add, hrem_e]; ac_rfl
          _ = (((d + 1) :: rest_a : List ℕ) : Multiset ℕ) := hpa
          _ = (rest_a : Multiset ℕ) + {d + 1} := by simp only [coe_cons_add]; ac_rfl
      have hperm_rb : ((x + 2) :: rem').Perm rest_b := by
        
        rw [← Multiset.coe_eq_coe] at hpb ⊢
        have hrem_e : (rem : Multiset ℕ) = (rem' : Multiset ℕ) + {d + 1} := by
          dsimp [rem']
          rw [← Multiset.coe_erase, ← erase_add_singleton (Multiset.mem_coe.mpr hd_in_rem)]
        apply add_right_cancel (b := ({d + 1} : Multiset ℕ))
        calc (((x + 2) :: rem' : List ℕ) : Multiset ℕ) + {d + 1}
            = (((x + 2) :: rem : List ℕ) : Multiset ℕ) := by simp only [coe_cons_add, hrem_e]; ac_rfl
          _ = (((d + 1) :: rest_b : List ℕ) : Multiset ℕ) := hpb
          _ = (rest_b : Multiset ℕ) + {d + 1} := by simp only [coe_cons_add]; ac_rfl
      have hspl_rb : (rest_b : Multiset ℕ) + {x} = (rest_a : Multiset ℕ) + {x + 2} := by
        rw [← Multiset.coe_eq_coe] at hperm_ra hperm_rb
        rw [← hperm_ra, ← hperm_rb]; simp only [coe_cons_add]; ac_rfl
      have hpos_rb : ∀ w ∈ rest_b.take (d + 1), 1 ≤ w := by
        refine all_pos_take_of_filter_card (sortedDesc_tail hsb) (d + 1) hlen_rb ?_
        have hc_ra := filter_pos_card_take (d + 1) hlen_a hpos_a
        have heq_f := congrArg (fun M : Multiset ℕ => (M.filter (1 ≤ ·)).card) hspl_rb
        simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at heq_f
        split_ifs at heq_f <;>
          simp only [Multiset.card_singleton, multiset_empty_card] at heq_f <;> omega
      have hx_le_t : x ≤ t := by
        have h1 := getD_eq_getElem (l := ((d + 1) :: rest_a)) (i := d + 2) (by simp; omega)
        simpa [t] using h1 ▸ hx_le
      have hHa_hd_lt_len : (havelHakimiStep ((d + 1) :: rest_a)).headD 0 + 1 <
          (havelHakimiStep ((d + 1) :: rest_a)).length := by
        rw [havelHakimiStep_length_cons]
        obtain ⟨hd_a, tl, h_eq⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
        have hmem : hd_a ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
        rw [h_eq, headD_cons]
        have hle_d1 : hd_a ≤ d + 1 := by
          rcases Multiset.mem_add.mp hmem with hT | hD
          · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
            have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
          · exact sortedDesc_head_ge hsa (List.mem_of_mem_drop (Multiset.mem_coe.mp hD))
        by_cases heq : hd_a = d + 1
        · have hdt : t = d + 1 := by
            rcases Multiset.mem_add.mp hmem with hT | hD
            · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
              have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
            · have := hD_le_t hd_a hD; have : t ≤ d + 1 := sortedDesc_head_ge hsa (List.getElem_mem _); omega
          have hx_all : x ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
          rw [hsplit_a] at hx_all
          have hx_D : x ∈ D_a.erase t := by
            rw [Multiset.mem_erase_of_ne (by omega : x ≠ t)]
            rcases Multiset.mem_add.mp hx_all with hxT | hxD
            · exact False.elim (by have := hu_le_T x hxT; omega)
            · exact hxD
          have hDc : 2 ≤ D_a.card := by
            have h1 := erase_add_singleton ht_mem_D
            have h2 : 0 < (D_a.erase t).card := Multiset.card_pos.mpr (by intro h0; rw [h0] at hx_D; simp at hx_D)
            rw [h1, Multiset.card_add, Multiset.card_singleton]; omega
          have := congrArg Multiset.card hsplit_a
          simp only [Multiset.coe_card, Multiset.card_add, hTa_card] at this
          omega
        · omega
      let hd_a := (havelHakimiStep ((d + 1) :: rest_a)).headD 0
      have hhd_le_d1 : hd_a ≤ d + 1 := by
        obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
        have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
        dsimp only [hd_a]; rw [h_eq, headD_cons]
        rcases Multiset.mem_add.mp hz with hT | hD
        · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
          have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
        · exact sortedDesc_head_ge hsa (List.mem_of_mem_drop (Multiset.mem_coe.mp hD))
      by_cases hx2_u : x + 2 ≤ u
      · have hx_in_D : x ∈ D_a := by
          have hx_all : x ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
          rw [hsplit_a] at hx_all
          rcases Multiset.mem_add.mp hx_all with hxT | hxD
          · exact False.elim (by have := hu_le_T x hxT; omega)
          · exact hxD
        let D0 := D_a.erase x
        have hDa_eq : D_a = D0 + {x} := by exact erase_add_singleton hx_in_D
        let D_b := D0 + {x + 2}
        have hsplit_rb : (rest_b : Multiset ℕ) = T_a + D_b := by
          apply add_right_cancel (b := {x})
          rw [hspl_rb, hsplit_a, hDa_eq]; simp only [D_b]; ac_rfl
        have htop_b : ∀ p ∈ T_a, ∀ q ∈ D_b, q ≤ p := by
          intro p hp q hq
          have hpu := hu_le_T p hp
          rcases Multiset.mem_add.mp hq with hq0 | hqx
          · exact htop_a p hp q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))
          · rw [Multiset.mem_singleton] at hqx; omega
        have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_rb hTa_card htop_b
        have hHb_coe : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) =
            T_a.map (· - 1) + D0 + {x + 2} := by rw [hHb_eq, Multiset.sort_eq]; simp only [D_b]; ac_rfl
        by_cases hx2_hd : x + 2 ≤ hd_a
        · let remA := (T_a.map (· - 1) + D0).sort (· ≥ ·)
          have hrem_coe : (remA : Multiset ℕ) = T_a.map (· - 1) + D0 := Multiset.sort_eq _ _
          have hpermA : (x :: remA).Perm (havelHakimiStep ((d + 1) :: rest_a)) := by
            rw [← Multiset.coe_eq_coe, hHa_coe, hDa_eq, coe_cons_add, hrem_coe]; ac_rfl
          have hpermB : ((x + 2) :: remA).Perm (havelHakimiStep ((d + 1) :: rest_b)) := by
            rw [← Multiset.coe_eq_coe, hHb_coe, coe_cons_add, hrem_coe]; ac_rfl
          have hHb_hd_le : (havelHakimiStep ((d + 1) :: rest_b)).headD 0 ≤ hd_a + 1 := by
            cases h : havelHakimiStep ((d + 1) :: rest_b) with
            | nil => simp
            | cons z _ =>
              have hmem_b : z ∈ havelHakimiStep ((d + 1) :: rest_b) := by rw [h]; simp
              have hz : z ∈ ((x + 2) :: remA : List ℕ) := hpermB.mem_iff.mpr hmem_b
              rw [headD_cons]
              rcases List.mem_cons.mp hz with rfl | hrm
              · omega
              · have hm : z ∈ havelHakimiStep ((d + 1) :: rest_a) :=
                  hpermA.mem_iff.mp (List.mem_cons_of_mem _ hrm)
                exact Nat.le_succ_of_le (sortedDesc_head_ge_all hHa_sorted hm)
          have hcnt : hd_a + 2 ≤ ((havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ).filter (x ≤ ·)).card := by
            rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
              hTa_flt_le x (by omega), Multiset.card_map, hTa_card]
            have hxf : ({x} : Multiset ℕ).filter (x ≤ ·) = {x} := by
              rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
            rw [hxf, Multiset.card_singleton]
            by_cases hhd_d1 : hd_a = d + 1
            · have hdt : t = d + 1 := by
                obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
                  (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
                have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
                have hz_eq : z = d + 1 := by dsimp only [hd_a] at hhd_d1; rw [h_eq, headD_cons] at hhd_d1; exact hhd_d1
                rcases Multiset.mem_add.mp hz with hT | hD
                · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
                  have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
                · have := hD_le_t z hD; have : t ≤ d + 1 := sortedDesc_head_ge hsa (List.getElem_mem _); omega
              have ht_in_D0 : t ∈ D0 := (Multiset.mem_erase_of_ne (by omega : t ≠ x)).mpr ht_mem_D
              have hD0c : 1 ≤ (D0.filter (x ≤ ·)).card := Multiset.card_pos.mpr (by
                intro h0; have hm : t ∈ D0.filter (x ≤ ·) := Multiset.mem_filter.mpr ⟨ht_in_D0, hx_le_t⟩
                rw [h0] at hm; simp at hm)
              omega
            · omega
          have hcut := getD_of_count_ge_sortedDesc hHa_sorted hHa_hd_lt_len hcnt
          exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb,
            ⟨hHa_sorted, hHb_sorted, hHa_len, hHa_hd_lt_len, hHb_hd_le,
              Or.inr ⟨x, remA, by omega, hpermA, hpermB, hcut, hx2_hd⟩⟩⟩⟩
        · have hu1_mem : u - 1 ∈ havelHakimiStep ((d + 1) :: rest_a) := by
            rw [← Multiset.mem_coe, hHa_coe]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨u, hu_mem_T, rfl⟩))
          have hle_hd := sortedDesc_head_ge_all hHa_sorted hu1_mem
          have hu_eq : u = hd_a + 1 := by omega
          let T0 := T_a.erase u
          have hTa_eq : T_a = T0 + {u} := by exact erase_add_singleton hu_mem_T
          let R := T0.map (· - 1) + D0
          let y := hd_a
          have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {x, y} := by
            rw [hHa_coe, hTa_eq, hDa_eq, Multiset.map_add, Multiset.map_singleton, show u - 1 = y by omega]
            simp only [R, coe_pair_add]; ac_rfl
          have hB : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) = R + {x + 1, y + 1} := by
            rw [hHb_coe, hTa_eq, Multiset.map_add, Multiset.map_singleton,
              show u - 1 = x + 1 by omega, show y + 1 = x + 2 by omega]
            simp only [R, coe_pair_add]; ac_rfl
          have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_b)) := by
            refine inv_of_pair_shift hHa_sorted hHb_sorted hHa_len hHa_hd_lt_len R (by omega : x ≤ y) hA hB
              (fun _ => ?_) (fun _ _ => ?_)
            · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le x (by omega), Multiset.card_map, hTa_card]
              have hxf : ({x} : Multiset ℕ).filter (x ≤ ·) = {x} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
              rw [hxf, Multiset.card_singleton]; omega
            · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le x (by omega), Multiset.card_map, hTa_card]
              have hxf : ({x} : Multiset ℕ).filter (x ≤ ·) = {x} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; exact le_rfl
              rw [hxf, Multiset.card_singleton]
              have hu_le_d1 : u ≤ d + 1 := sortedDesc_head_ge hsa (List.getElem_mem _)
              omega
          exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb, hinv_hh⟩⟩
      · by_cases hx1_eq_u : x + 1 = u
        · have hx_in_D : x ∈ D_a := by
            have hx_all : x ∈ (rest_a : Multiset ℕ) := by rw [← Multiset.coe_eq_coe.mpr hperm_ra]; simp
            rw [hsplit_a] at hx_all
            rcases Multiset.mem_add.mp hx_all with hxT | hxD
            · exact False.elim (by have := hu_le_T x hxT; omega)
            · exact hxD
          let T0 := T_a.erase u
          let D0 := D_a.erase x
          have hTa_eq : T_a = T0 + {u} := by exact erase_add_singleton hu_mem_T
          have hDa_eq : D_a = D0 + {x} := by exact erase_add_singleton hx_in_D
          let T_b := T0 + {u + 1}
          let D_b := D0 + {u}
          have hTb_card : T_b.card = d + 1 := by
            have := congrArg Multiset.card hTa_eq
            simp only [Multiset.card_add, Multiset.card_singleton, hTa_card] at this
            simp [T_b, ← this]
          have hsplit_rb : (rest_b : Multiset ℕ) = T_b + D_b := by
            apply add_right_cancel (b := {x})
            rw [hspl_rb, hsplit_a, hTa_eq, hDa_eq, show x + 2 = u + 1 by omega]
            simp only [T_b, D_b]; ac_rfl
          have htop_b : ∀ p ∈ T_b, ∀ q ∈ D_b, q ≤ p := by
            intro p hp q hq
            have hq_le : q ≤ u := by
              rcases Multiset.mem_add.mp hq with hq0 | hqu
              · exact le_trans (hD_le_t q (by rw [hDa_eq]; exact Multiset.mem_add.mpr (Or.inl hq0))) htu
              · rw [Multiset.mem_singleton] at hqu; omega
            rcases Multiset.mem_add.mp hp with hp0 | hpu
            · exact le_trans hq_le (hu_le_T p (by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0)))
            · rw [Multiset.mem_singleton] at hpu; omega
          have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_rb hTb_card htop_b
          let p' := u - 1
          let R := T0.map (· - 1) + D0
          have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {p', p'} := by
            rw [hHa_coe, hTa_eq, hDa_eq, Multiset.map_add, Multiset.map_singleton, show x = p' by omega]
            simp only [R, coe_pair_add]; ac_rfl
          have hB : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) = R + {p' + 1, p' + 1} := by
            have h1 : u + 1 - 1 = u := by omega
            have h2 : 1 + u - 1 = u := by omega
            rw [hHb_eq, Multiset.sort_eq, Multiset.map_add, Multiset.map_singleton]
            simp only [T_b, D_b, R, h1, h2, p', Nat.sub_add_cancel hu_pos, coe_pair_add]; ac_rfl
          have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_b)) := by
            refine inv_of_pair_shift hHa_sorted hHb_sorted hHa_len hHa_hd_lt_len R le_rfl hA hB
              (fun _ => ?_) (fun _ _ => ?_)
            · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le p' le_rfl, Multiset.card_map, hTa_card]
              have hxf : ({x} : Multiset ℕ).filter (p' ≤ ·) = {x} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
              rw [hxf, Multiset.card_singleton]; omega
            · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le p' le_rfl, Multiset.card_map, hTa_card]
              have hxf : ({x} : Multiset ℕ).filter (p' ≤ ·) = {x} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
              rw [hxf, Multiset.card_singleton]
              by_cases hhd_d1 : hd_a = d + 1
              · have hdt : t = d + 1 := by
                  obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
                    (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
                  have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
                  have hz_eq : z = d + 1 := by dsimp only [hd_a] at hhd_d1; rw [h_eq, headD_cons] at hhd_d1; exact hhd_d1
                  rcases Multiset.mem_add.mp hz with hT | hD
                  · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
                    have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
                  · have := hD_le_t z hD; have : t ≤ d + 1 := sortedDesc_head_ge hsa (List.getElem_mem _); omega
                have hxp_le_t : p' ≤ t := by omega
                have ht_in_D0 : t ∈ D0 := (Multiset.mem_erase_of_ne (by omega : t ≠ x)).mpr ht_mem_D
                have hD0c : 1 ≤ (D0.filter (p' ≤ ·)).card := Multiset.card_pos.mpr (by
                  intro h0; have hm : t ∈ D0.filter (p' ≤ ·) := Multiset.mem_filter.mpr ⟨ht_in_D0, hxp_le_t⟩
                  rw [h0] at hm; simp at hm)
                omega
              · omega
          exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb, hinv_hh⟩⟩
        · have hx_eq_u : x = u := by omega
          subst hx_eq_u
          have hut_eq : u = t := le_antisymm (by omega) htu
          let T0 := T_a.erase u
          let D0 := D_a.erase u
          have hTa_eq : T_a = T0 + {u} := by exact erase_add_singleton hu_mem_T
          have hDa_eq : D_a = D0 + {u} := by exact erase_add_singleton (hut_eq.symm ▸ ht_mem_D)
          let T_b := T0 + {u + 2}
          have hTb_card : T_b.card = d + 1 := by
            have := congrArg Multiset.card hTa_eq
            simp only [Multiset.card_add, Multiset.card_singleton, hTa_card] at this
            simp [T_b, ← this]
          have hsplit_rb : (rest_b : Multiset ℕ) = T_b + D_a := by
            apply add_right_cancel (b := {u})
            rw [hspl_rb, hsplit_a, hTa_eq]; simp only [T_b]; ac_rfl
          have htop_b : ∀ p ∈ T_b, ∀ q ∈ D_a, q ≤ p := by
            intro p hp q hq
            have hq_le : q ≤ u := le_trans (hD_le_t q hq) htu
            rcases Multiset.mem_add.mp hp with hp0 | hpu
            · exact le_trans hq_le (hu_le_T p (by rw [hTa_eq]; exact Multiset.mem_add.mpr (Or.inl hp0)))
            · rw [Multiset.mem_singleton] at hpu; omega
          have hHb_eq := hh_eq_of_split (sortedDesc_tail hsb) hsplit_rb hTb_card htop_b
          let p' := u - 1
          let q' := u
          let R := T0.map (· - 1) + D0
          have hA : (havelHakimiStep ((d + 1) :: rest_a) : Multiset ℕ) = R + {p', q'} := by
            rw [hHa_coe, hTa_eq, hDa_eq, Multiset.map_add, Multiset.map_singleton]
            simp only [R, p', q', coe_pair_add]; ac_rfl
          have hB : (havelHakimiStep ((d + 1) :: rest_b) : Multiset ℕ) = R + {p' + 1, q' + 1} := by
            have h1 : u + 2 - 1 = u + 1 := by omega
            have h2 : 2 + u - 1 = u + 1 := by omega
            rw [hHb_eq, Multiset.sort_eq, Multiset.map_add, Multiset.map_singleton]
            simp only [T_b, R, h1, h2, hDa_eq, p', q', Nat.sub_add_cancel hu_pos, coe_pair_add]; ac_rfl
          have hinv_hh : inv (havelHakimiStep ((d + 1) :: rest_a)) (havelHakimiStep ((d + 1) :: rest_b)) := by
            refine inv_of_pair_shift hHa_sorted hHb_sorted hHa_len hHa_hd_lt_len R (by omega : p' ≤ q') hA hB
              (fun _ => ?_) (fun _ _ => ?_)
            · rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le p' le_rfl, Multiset.card_map, hTa_card]
              have huf : ({u} : Multiset ℕ).filter (p' ≤ ·) = {u} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
              rw [huf, Multiset.card_singleton]; omega
            · have hhd_le_d : hd_a ≤ d := by
                obtain ⟨z, tl, h_eq⟩ := List.exists_cons_of_ne_nil
                  (List.ne_nil_of_length_pos (by omega : 0 < (havelHakimiStep ((d + 1) :: rest_a)).length))
                have hz : z ∈ T_a.map (· - 1) + D_a := by rw [← hHa_coe, h_eq]; simp
                dsimp only [hd_a]; rw [h_eq, headD_cons]
                rcases Multiset.mem_add.mp hz with hT | hD
                · rcases Multiset.mem_map.mp hT with ⟨w, hw, hw_eq⟩
                  have := sortedDesc_head_ge hsa (List.mem_of_mem_take (Multiset.mem_coe.mp hw)); omega
                · have := hD_le_t z hD; omega
              rw [hHa_coe, hDa_eq, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
                hTa_flt_le p' le_rfl, Multiset.card_map, hTa_card]
              have huf : ({u} : Multiset ℕ).filter (p' ≤ ·) = {u} := by
                rw [Multiset.filter_eq_self]; intro w hw; rw [Multiset.mem_singleton] at hw; subst hw; omega
              rw [huf, Multiset.card_singleton]; omega
          exact ⟨rest_b, Or.inr ⟨rfl, hlen_rb, hpos_rb, hinv_hh⟩⟩

/-! ### Part 4: Mutual strong induction and `residue_le_indepNum` -/

/-- Combined strong induction invariant at length `n`:
Part A: `ValidHH a → SortedDesc b → dom a b → ValidHH b ∧ dom (elimSeq a) (elimSeq b)`.
Part B: `ValidHH a → inv a b → ValidHH b ∧ domPlusOne (elimSeq a) (elimSeq b)`. -/
private theorem validHH_dom_and_inv_elimSeq : ∀ n : ℕ,
    (∀ a b : List ℕ, a.length = n → ValidHH a → SortedDesc b → dom a b →
      ValidHH b ∧ dom (elimSeq a) (elimSeq b)) ∧
    (∀ a b : List ℕ, a.length = n → ValidHH a → inv a b →
      ValidHH b ∧ domPlusOne (elimSeq a) (elimSeq b)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have partA : ∀ a b : List ℕ, a.length = n → ValidHH a → SortedDesc b → dom a b →
        ValidHH b ∧ dom (elimSeq a) (elimSeq b) := by
      intro a b hn ha hb hab
      refine elemStep_induction_on_dom (P := fun x y =>
          x.length = n → ValidHH x → SortedDesc y → ValidHH y ∧ dom (elimSeq x) (elimSeq y))
        (fun x _ hx _ => ⟨hx, dom_refl _⟩)
        (fun x s y hx hy hs hsy hrec hx_len hx_v _ => ?_)
        (validHH_sortedDesc ha) hb hab hn ha hb
      have hs_sorted := elemStep_sortedDesc hx hs
      have hs_len : s.length = n := by rw [← (elemStep_dom hs).1, hx_len]
      have hs_step : ∃ (vs : ValidHH s), dom (elimSeq x) (elimSeq s) := by
        by_cases hzero : ∃ (j : ℕ) (hi0 : 0 < x.length) (hj : j < x.length),
            0 < j ∧ x[j] + 2 ≤ x[0] ∧
            (∀ i' (hi' : i' < x.length), 0 < i' → x[i'] < x[0]) ∧
            (∀ j' (hj' : j' < j), x[j] < x[j']'(lt_trans hj' hj)) ∧
            s = (x.set 0 (x[0] - 1)).set j (x[j] + 1)
        · rcases hzero with ⟨j, hi0, hj, hij0, hgap, hi_max, hj_min, hs_eq⟩
          obtain ⟨d, rest_x, rest_s, hd1, hx_c, hs_c, hs_s, hlen_rs, hpos_rs, hinv_hh⟩ :=
            elemStep_zero_step hx_v hi0 hj hij0 hgap hi_max hj_min hs_eq
          have hlt : (havelHakimiStep x).length < n := by
            rw [← hx_len, hx_c, havelHakimiStep_length_cons, List.length_cons]; simp
          have hHHx : ValidHH (havelHakimiStep x) := validHH_havelHakimiStep hx_v
          obtain ⟨hHHs, hdom_plus⟩ := (ih _ hlt).2 _ _ rfl hHHx hinv_hh
          have hValid_s : ValidHH s := by
            obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
            have hs_c' : s = (d' + 1) :: rest_s := hd' ▸ hs_c
            rw [hs_c', ValidHH]
            exact ⟨hs_c' ▸ hs_s, hd' ▸ hlen_rs, hd' ▸ hpos_rs, hs_c' ▸ hHHs⟩
          have hdom_e : dom (elimSeq x) (elimSeq s) := by
            rw [hx_c, hs_c] at hdom_plus
            rw [hx_c, hs_c, elimSeq_cons, elimSeq_cons]
            exact dom_cons_of_domPlusOne (by omega) hdom_plus
          exact ⟨hValid_s, hdom_e⟩
        · have hi_ge1 : ∀ i j (hi : i < x.length) (hj : j < x.length),
              i < j → x[j] + 2 ≤ x[i] →
              (∀ i' (hi' : i' < x.length), i < i' → x[i'] < x[i]) →
              (∀ j' (hj' : j' < j), x[j] < x[j']'(lt_trans hj' hj)) →
              s = (x.set i (x[i] - 1)).set j (x[j] + 1) → 1 ≤ i := by
            intro i j hi hj hij hgap hi_max hj_min hs_eq
            by_contra hi0
            have : i = 0 := by omega
            subst this
            exact hzero ⟨j, hi, hj, hij, hgap, hi_max, hj_min, hs_eq⟩
          obtain ⟨d, rest_x, rest_s, hx_c, hs_c, hs_s, hlen_rs, hpos_rs, hdom_hh⟩ :=
            elemStep_ge1_step hx_v hs hi_ge1
          have hlt : (havelHakimiStep x).length < n := by
            rw [← hx_len, hx_c, havelHakimiStep_length_cons, List.length_cons]; simp
          have hHHx : ValidHH (havelHakimiStep x) := validHH_havelHakimiStep hx_v
          obtain ⟨hHHs, hdom_sub⟩ := (ih _ hlt).1 _ _ rfl hHHx (sortedDesc_havelHakimiStep _) hdom_hh
          have hValid_s : ValidHH s := by
            rw [hs_c, ValidHH]
            exact ⟨hs_c ▸ hs_s, hlen_rs, hpos_rs, hs_c ▸ hHHs⟩
          have hdom_e : dom (elimSeq x) (elimSeq s) := by
            rw [hx_c, hs_c] at hdom_sub
            rw [hx_c, hs_c, elimSeq_cons, elimSeq_cons]
            refine ⟨by simp [hdom_sub.1], by simp [List.sum_cons, hdom_sub.2.1], fun k => ?_⟩
            cases k with
            | zero => simp
            | succ k' => simp only [List.take_succ_cons, List.sum_cons]; have := hdom_sub.2.2 k'; omega
          exact ⟨hValid_s, hdom_e⟩
      rcases hs_step with ⟨hs_v, hdom_xs⟩
      obtain ⟨hy_v, hdom_sy⟩ := hrec hs_len hs_v hy
      exact ⟨hy_v, dom_trans hdom_xs hdom_sy⟩
    have partB : ∀ a b : List ℕ, a.length = n → ValidHH a → inv a b →
        ValidHH b ∧ domPlusOne (elimSeq a) (elimSeq b) := by
      intro a b hn ha hinv
      rcases hinv with ⟨hsa, hsb, hlen2, hlt_len, hb_hd_le, hbr⟩
      cases ha_list : a with
      | nil => simp [ha_list] at hlen2
      | cons d0 rest_a =>
        cases d0 with
        | zero =>
          have hall0 : ∀ z ∈ (0 :: rest_a), z = 0 := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · rfl
            · exact havelHakimiStep_zero_sorted (by simpa [ha_list, ValidHH] using ha) z hz'
          rcases hbr with ⟨x, y, rem, hxy, hpa, hpb, _⟩ | ⟨x, rem, hd_pos, _⟩
          · have hx0 : x = 0 := hall0 x (ha_list ▸ hpa.mem_iff.mp List.mem_cons_self)
            have hy0 : y = 0 :=
              hall0 y (ha_list ▸ hpa.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self))
            subst hx0 hy0
            have hrem0 : ∀ z ∈ rem, z = 0 := fun z hz =>
              hall0 z (ha_list ▸ hpa.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
            let zeros : List ℕ := List.replicate rem.length 0
            have hrem_eq : rem = zeros := List.eq_replicate_iff.mpr ⟨rfl, hrem0⟩
            have hb_eq : b = 1 :: 1 :: zeros := by
              refine sortedDesc_perm_eq hsb ?_ (by simpa [← hrem_eq] using hpb.symm)
              rw [SortedDesc, List.pairwise_cons]
              refine ⟨fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'
                · omega
                · simp [zeros] at hz'; omega, ?_⟩
              rw [List.pairwise_cons]
              exact ⟨fun z hz => by simp [zeros] at hz; omega,
                List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
            have ha_eq_rep : (0 :: rest_a) = List.replicate (rem.length + 2) 0 := by
              have hlen_ra : (0 :: rest_a).length = rem.length + 2 := by
                rw [← ha_list, ← hpa.length_eq]; simp
              exact List.eq_replicate_iff.mpr ⟨hlen_ra, hall0⟩
            have hHb_zeros : havelHakimiStep (1 :: 1 :: zeros) = List.replicate (rem.length + 1) 0 := by
              refine sortedDesc_perm_eq (sortedDesc_havelHakimiStep _)
                (List.pairwise_replicate.mpr (Or.inr le_rfl)) ?_
              rw [← Multiset.coe_eq_coe]
              unfold havelHakimiStep; dsimp only; rw [List.splitAt_eq]; dsimp only
              rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)]
              simp [zeros, List.replicate_succ]
            have hHb_valid : ValidHH (havelHakimiStep b) := by
              rw [hb_eq, hHb_zeros, List.replicate_succ, ValidHH, ← List.replicate_succ]
              exact List.pairwise_replicate.mpr (Or.inr (le_refl (0 : ℕ)))
            have hValid_b : ValidHH b := by
              rw [hb_eq, ValidHH]
              refine ⟨by rw [← hb_eq]; exact hsb, by simp [zeros], fun z hz => ?_, ?_⟩
              · rw [List.take_succ_cons] at hz; simp at hz; omega
              · rw [← hb_eq]; exact hHb_valid
            have helim_zero : ∀ m : ℕ, elimSeq (List.replicate m 0) = List.replicate m 0 := by
              intro m
              induction m with
              | zero => simp [elimSeq]
              | succ m ihm =>
                cases m with
                | zero => simp [elimSeq, havelHakimiStep]
                | succ m' =>
                  rw [List.replicate_succ, elimSeq]
                  have hstep : havelHakimiStep (0 :: List.replicate (m' + 1) 0) = List.replicate (m' + 1) 0 := by
                    refine sortedDesc_perm_eq (sortedDesc_havelHakimiStep _)
                      (List.pairwise_replicate.mpr (Or.inr le_rfl)) ?_
                    rw [← Multiset.coe_eq_coe]
                    unfold havelHakimiStep; dsimp only; rw [List.splitAt_eq]; dsimp only
                    rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)]; simp
                  rw [hstep, ihm]
            have helim_b : elimSeq b = 1 :: List.replicate (rem.length + 1) 0 := by
              rw [hb_eq, elimSeq, hHb_zeros, helim_zero]
            have helim_a : elimSeq (0 :: rest_a) = List.replicate (rem.length + 2) 0 := by
              rw [ha_eq_rep, helim_zero]
            refine ⟨hValid_b, ?_⟩
            rw [helim_a, helim_b]
            refine ⟨by simp, by simp [List.sum_replicate], fun k => ?_⟩
            cases k with
            | zero => simp
            | succ k' => simp [List.take_succ_cons, List.sum_replicate]
          · simp [ha_list] at hd_pos
        | succ d =>
          have hha_valid : ValidHH ((d + 1) :: rest_a) := ha_list ▸ ha
          obtain ⟨rest_b, hcase⟩ := inv_succ_step rfl hha_valid
            (show inv ((d + 1) :: rest_a) b from ha_list ▸ ⟨hsa, hsb, hlen2, hlt_len, hb_hd_le, hbr⟩)
          have hlt : (havelHakimiStep ((d + 1) :: rest_a)).length < n := by
            rw [havelHakimiStep_length_cons, ← hn, ha_list, List.length_cons]; simp
          have hHHa : ValidHH (havelHakimiStep ((d + 1) :: rest_a)) := validHH_havelHakimiStep hha_valid
          rcases hcase with ⟨hb_eq, hlen_rb, hpos_rb, hdom_hh⟩ | ⟨hb_eq, hlen_rb, hpos_rb, hinv_hh⟩
          · obtain ⟨hHHb, hdom_e⟩ := (ih _ hlt).1 _ _ rfl hHHa (sortedDesc_havelHakimiStep _) hdom_hh
            have hValid_b : ValidHH b := by
              rw [hb_eq, ValidHH]
              exact ⟨hb_eq ▸ hsb, hlen_rb, hpos_rb, hb_eq ▸ hHHb⟩
            have hdom_p : domPlusOne (elimSeq ((d + 1) :: rest_a)) (elimSeq b) := by
              rw [hb_eq] at hdom_e
              rw [hb_eq, elimSeq_cons, elimSeq_cons]
              exact domPlusOne_cons_of_dom hdom_e
            exact ⟨hValid_b, hdom_p⟩
          · obtain ⟨hHHb, hdom_p⟩ := (ih _ hlt).2 _ _ rfl hHHa hinv_hh
            have hValid_b : ValidHH b := by
              rw [hb_eq, ValidHH]
              exact ⟨hb_eq ▸ hsb, hlen_rb, hpos_rb, hb_eq ▸ hHHb⟩
            have hdom_p' : domPlusOne (elimSeq ((d + 1) :: rest_a)) (elimSeq b) := by
              rw [hb_eq] at hdom_p
              rw [hb_eq, elimSeq_cons, elimSeq_cons]
              exact domPlusOne_cons_same hdom_p
            exact ⟨hValid_b, hdom_p'⟩
    exact ⟨partA, partB⟩

theorem dom_elimSeq_of_dom {a b : List ℕ} (ha : ValidHH a) (hb : SortedDesc b) (hab : dom a b) :
    dom (elimSeq a) (elimSeq b) :=
  ((validHH_dom_and_inv_elimSeq a.length).1 a b rfl ha hb hab).2

private lemma indepNum_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] :
    (G.induce S).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨I, hIN⟩ := (G.induce S).exists_isNIndepSet_indepNum
  have hI_indep : (G.induce S).IsIndepSet (I : Set {x : V // x ∈ S}) := hIN.isIndepSet
  have hI_card : I.card = (G.induce S).indepNum := hIN.card_eq
  let J := I.image Subtype.val
  have hJ_card : J.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
  have hJ_indep : G.IsIndepSet (J : Set V) := by
    intro x hx y hy hne
    rw [Finset.coe_image, Set.mem_image] at hx hy
    rcases hx with ⟨⟨x', hxS⟩, hxI, rfl⟩
    rcases hy with ⟨⟨y', hyS⟩, hyI, rfl⟩
    exact hI_indep hxI hyI fun h => hne (congrArg Subtype.val h)
  calc (G.induce S).indepNum = I.card := hI_card.symm
    _ = J.card := hJ_card.symm
    _ ≤ G.indepNum := hJ_indep.card_le_indepNum

private lemma residue_zero_maxDeg_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : G.maxDegree = 0) :
    SimpleGraph.residue G ≤ G.indepNum := by
  have hall0 : ∀ v : V, G.degree v = 0 := fun v => by
    have := G.degree_le_maxDegree v; omega
  have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
    intro u v hadj
    have : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    have := hall0 u; omega
  have hindep : G.IsIndepSet ((Finset.univ : Finset V) : Set V) := fun u _ v _ _ => hno_edge u v
  have hind_ge : Fintype.card V ≤ G.indepNum := by
    simpa using hindep.card_le_indepNum
  have hres_le : SimpleGraph.residue G ≤ Fintype.card V := by
    rw [SimpleGraph.residue, ← degList_length G]
    exact residueAux_le_length (degList G)
  omega

/-- Main Havel–Hakimi residue bound: `SimpleGraph.residue G ≤ G.indepNum`. -/
theorem residue_le_indepNum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph.residue G ≤ G.indepNum := by
  have hind : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → SimpleGraph.residue H ≤ H.indepNum := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ H _ hn
      by_cases hEmpty : IsEmpty W
      · have hempty : degList H = [] := by
          rw [← List.length_eq_zero_iff, degList_length]
          exact Fintype.card_eq_zero_iff.mpr hEmpty
        rw [SimpleGraph.residue]
        change residueAux (degList H) ≤ H.indepNum
        rw [hempty, residueAux]
        exact Nat.zero_le _
      · have : Nonempty W := not_isEmpty_iff.mp hEmpty
        by_cases hmax0 : H.maxDegree = 0
        · exact residue_zero_maxDeg_eq_card H hmax0
        · obtain ⟨v, hv_eq⟩ := H.exists_maximal_degree_vertex
          have hv : ∀ u, H.degree u ≤ H.degree v := fun u => by
            rw [← hv_eq]; exact H.degree_le_maxDegree u
          have hv_pos : 1 ≤ H.degree v := by omega
          obtain ⟨d, hd⟩ : ∃ d, H.degree v = d + 1 := ⟨H.degree v - 1, by omega⟩
          let rest := ((Finset.univ.erase v).val.map fun u => H.degree u).sort (· ≥ ·)
          have hcons : degList H = (d + 1) :: rest := by
            have hperm : (degList H).Perm ((d + 1) :: rest) := by
              rw [← Multiset.coe_eq_coe]
              change (degList H : Multiset ℕ) = (d + 1) ::ₘ (rest : Multiset ℕ)
              rw [degList_perm]
              have hrest : (rest : Multiset ℕ) = (Finset.univ.erase v).val.map fun u => H.degree u :=
                Multiset.sort_eq _ _
              rw [hrest, ← hd]
              have hv_mem : v ∈ (Finset.univ : Finset W) := Finset.mem_univ v
              conv_lhs =>
                rw [← Finset.insert_erase hv_mem,
                  Finset.insert_val_of_notMem (Finset.notMem_erase v Finset.univ), Multiset.map_cons]
            have hsorted : SortedDesc ((d + 1) :: rest) := by
              rw [SortedDesc, List.pairwise_cons]
              refine ⟨fun x hx => ?_, Multiset.pairwise_sort _ _⟩
              have hx' : x ∈ (rest : Multiset ℕ) := hx
              rw [Multiset.sort_eq, Multiset.mem_map] at hx'
              rcases hx' with ⟨u, _, rfl⟩
              have := hv u; omega
            exact sortedDesc_perm_eq (sortedDesc_degList H) hsorted hperm
          have hcard_lt : Fintype.card {x : W // x ∈ ({u : W | u ≠ v} : Set W)} < n := by
            have hn' : Fintype.card W = n := hn
            have hfin : Fintype.card {x : W // x ∈ ({u : W | u ≠ v} : Set W)} =
                (Finset.univ.erase v).card := by
              rw [Fintype.card_subtype]; congr 1; ext x; simp
            rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
            have hpos : 0 < Fintype.card W := Fintype.card_pos
            omega
          have hIH := ih _ hcard_lt {x : W // x ∈ ({u : W | u ≠ v} : Set W)}
            (H.induce {u : W | u ≠ v}) rfl
          have hdom : dom (degList (H.induce {u : W | u ≠ v})) (havelHakimiStep (degList H)) :=
            dom_degList_induce_havelHakimiStep H v hv
          have hdom_e : dom (elimSeq (degList (H.induce {u : W | u ≠ v})))
              (elimSeq (havelHakimiStep (degList H))) :=
            dom_elimSeq_of_dom (validHH_degList (H.induce {u : W | u ≠ v}))
              (sortedDesc_havelHakimiStep _) hdom
          have hres_le : residueAux (havelHakimiStep (degList H)) ≤
              residueAux (degList (H.induce {u : W | u ≠ v})) :=
            residueAux_le_of_dom_elimSeq (validHH_degList (H.induce {u : W | u ≠ v}))
              (validHH_havelHakimiStep (validHH_degList H)) hdom_e
          have hres_eq : SimpleGraph.residue H = residueAux (havelHakimiStep (degList H)) := by
            rw [SimpleGraph.residue]
            change residueAux (degList H) = residueAux (havelHakimiStep (degList H))
            rw [hcons, residueAux_succ_cons, ← hcons]
          have hsub_ind := indepNum_induce_le H {u : W | u ≠ v}
          change SimpleGraph.residue (H.induce {u : W | u ≠ v}) ≤
            (H.induce {u : W | u ≠ v}).indepNum at hIH
          rw [SimpleGraph.residue] at hIH
          change residueAux (degList (H.induce {u : W | u ≠ v})) ≤
            (H.induce {u : W | u ≠ v}).indepNum at hIH
          omega
  exact hind (Fintype.card V) V G rfl

end TxGraffiti1.ResidueBound
