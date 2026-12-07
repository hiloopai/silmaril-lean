module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Defs
public import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Explicit
import Init.Omega

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode

theorem encList_decList (n : Nat) : encList (decList n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decList]
    split
    · subst n; rfl
    · rename_i h
      have lt : (n - 1).unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      simp only [encList, ih _ lt, Nat.pair_unpair]
      omega

theorem decList_encList (l : List Nat) : decList (encList l) = l := by
  induction l with
  | nil => simp [decList, encList]
  | cons a l ih => rw [decList]; simp [encList, ih]

private def parityFn (x : Nat) : Nat :=
  if x.unpair.2.unpair.2.unpair.1 = 1 then Nat.pair 0 (x.unpair.2.unpair.2.unpair.2 + 1)
  else Nat.pair (x.unpair.2.unpair.2.unpair.1 + 1) x.unpair.2.unpair.2.unpair.2

private theorem parityFn_iter (n : Nat) :
    precFn (fun _ => 0) parityFn 0 n = Nat.pair (n % 2) (n / 2) := by
  induction n with
  | zero => rw [precFn_zero]; rfl
  | succ n ih =>
    rw [precFn_succ, ih, parityFn]
    simp only [Nat.unpair_pair]
    by_cases h : n % 2 = 1
    · simp only [h, ite_true]
      congr 1 <;> omega
    · simp only [h, ite_false]
      congr 1 <;> omega

theorem divMod2_eval (n : Nat) : divMod2.eval n = Part.some (Nat.pair (n % 2) (n / 2)) := by
  have r := comp_eval left_eval recValue_eval
  have q := comp_eval right_eval recValue_eval
  have step : ∀ x, (ifZero (call₂ dist (Code.left.comp recValue) (.const 1))
      (Code.zero.pair (Code.succ.comp (Code.right.comp recValue)))
      ((Code.succ.comp (Code.left.comp recValue)).pair (Code.right.comp recValue))).eval x =
      Part.some (parityFn x) := fun x => by
    refine (ifZero_eval (call₂_eval dist_eval r (Code.eval_const 1))
      (pair_eval zero_eval (comp_eval succ_eval q)) (pair_eval (comp_eval succ_eval r) q) x).trans ?_
    apply congrArg Part.some
    simp only [Nat.unpair_pair, parityFn]
    by_cases h : x.unpair.2.unpair.2.unpair.1 = 1
    · simp [h]
    · have h1 : (x.unpair.2.unpair.2.unpair.1 - 1) + (1 - x.unpair.2.unpair.2.unpair.1) ≠ 0 := by
        omega
      simp only [h, h1, ite_false]
  rw [divMod2, iterate_eval (f := fun _ => 0) (Code.eval_const 0) step]
  exact congrArg Part.some (parityFn_iter n)

theorem head_eval (x : Nat) : head.eval x = Part.some (x - 1).unpair.1 :=
  comp_eval left_eval pred_eval x

theorem tail_eval (x : Nat) : tail.eval x = Part.some (x - 1).unpair.2 :=
  comp_eval right_eval pred_eval x

@[simp] theorem head_encList (a : Nat) (l : List Nat) : (encList (a :: l) - 1).unpair.1 = a := by
  simp [encList]

@[simp] theorem tail_encList (a : Nat) (l : List Nat) :
    (encList (a :: l) - 1).unpair.2 = encList l := by
  simp [encList]

theorem cons_eval {ca cl : Code} {a l : Nat → Nat} (ha : ∀ x, ca.eval x = Part.some (a x))
    (hl : ∀ x, cl.eval x = Part.some (l x)) (x : Nat) :
    (cons ca cl).eval x = Part.some (Nat.pair (a x) (l x) + 1) :=
  comp_eval succ_eval (pair_eval ha hl) x

private theorem tail_encList' (l : List Nat) : (encList l - 1).unpair.2 = encList l.tail := by
  cases l <;> simp [encList]

theorem listDrop_eval (l : List Nat) (i : Nat) :
    listDrop.eval (Nat.pair (encList l) i) = Part.some (encList (l.drop i)) := by
  rw [listDrop, prec_eval Code.eval_id (comp_eval tail_eval recValue_eval)]
  congr 1
  induction i with
  | zero => rw [precFn_zero]; rfl
  | succ i ih =>
    rw [precFn_succ]
    simp only [Nat.unpair_pair, ih, tail_encList', List.tail_drop]

theorem listDrop_eval' (x : Nat) : listDrop.eval x =
    Part.some (encList ((decList x.unpair.1).drop x.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair x, ← encList_decList x.unpair.1]
  exact listDrop_eval _ _

theorem listGet_eval (l : List Nat) (i : Nat) :
    listGet.eval (Nat.pair (encList l) i) = Part.some (Encodable.encode l[i]?) := by
  rw [listGet, ifZero_eval listDrop_eval' zero_eval (comp_eval succ_eval (comp_eval head_eval
    listDrop_eval'))]
  simp only [Nat.unpair_pair, decList_encList]
  rcases h : l.drop i with _ | ⟨a, rest⟩
  · have : l[i]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length h
      simp at this
      omega
    simp [encList, this]
  · have : l[i]? = some a := by
      rw [← List.head?_drop, h]
      rfl
    simp [encList, this]

theorem listMapSucc_eval' (n : Nat) :
    listMapSucc.eval n = Part.some (encList ((decList n).map Nat.succ)) := by
  have child := comp_eval stackGet_eval (pair_eval right_eval (pair_eval left_eval
    (comp_eval tail_eval left_eval)))
  have step := ifZero_eval left_eval zero_eval (cons_eval (comp_eval succ_eval
    (comp_eval head_eval left_eval)) child)
  refine strongRec_eval step (f := fun n => encList ((decList n).map Nat.succ)) ?_ n
  intro n
  simp only [Nat.unpair_pair]
  by_cases h : n = 0
  · subst h; simp [decList, encList]
  · have small : (n - 1).unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
    simp only [h, ite_false, dropFn_stackFn _ small]
    conv_lhs => rw [decList]
    simp [h, encList]

theorem listMapSucc_eval (l : List Nat) :
    listMapSucc.eval (encList l) = Part.some (encList (l.map Nat.succ)) := by
  rw [listMapSucc_eval', decList_encList]

theorem length_le_encList (l : List Nat) : l.length ≤ encList l := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    simp only [List.length_cons, encList]
    have := Nat.right_le_pair a (encList l)
    omega

theorem listFold_eval {cs : Code} {g : Nat → Nat} (hg : ∀ x, cs.eval x = Part.some (g x))
    (l : List Nat) (acc : Nat) :
    (listFold cs).eval (Nat.pair (encList l) acc) =
      Part.some (l.foldl (fun a e => g (Nat.pair e a)) acc) := by
  have step : ∀ x, (listFoldStep cs).eval x = Part.some
      (if x.unpair.2.unpair.2.unpair.1 = 0 then x.unpair.2.unpair.2 else
        Nat.pair (x.unpair.2.unpair.2.unpair.1 - 1).unpair.2
          (g (Nat.pair (x.unpair.2.unpair.2.unpair.1 - 1).unpair.1 x.unpair.2.unpair.2.unpair.2))) :=
    fun x => ifZero_eval (comp_eval left_eval recValue_eval) recValue_eval
      (pair_eval (comp_eval tail_eval (comp_eval left_eval recValue_eval))
        (comp_eval hg (pair_eval (comp_eval head_eval (comp_eval left_eval recValue_eval))
          (comp_eval right_eval recValue_eval)))) x
  have rounds : ∀ k, precFn (fun x => x) (fun x => if x.unpair.2.unpair.2.unpair.1 = 0 then x.unpair.2.unpair.2
      else Nat.pair (x.unpair.2.unpair.2.unpair.1 - 1).unpair.2
        (g (Nat.pair (x.unpair.2.unpair.2.unpair.1 - 1).unpair.1 x.unpair.2.unpair.2.unpair.2)))
      (Nat.pair (encList l) acc) k =
      Nat.pair (encList (l.drop k)) ((l.take k).foldl (fun a e => g (Nat.pair e a)) acc) := by
    intro k
    induction k with
    | zero => rw [precFn_zero]; simp
    | succ k ih =>
      rw [precFn_succ, ih]
      simp only [Nat.unpair_pair]
      rcases h : l.drop k with _ | ⟨e, rest⟩
      · have len : l.length ≤ k := by
          have := congrArg List.length h
          simp at this
          omega
        simp [encList, List.take_of_length_le len, List.take_of_length_le (by omega : l.length ≤ k + 1),
          List.drop_eq_nil_of_le (by omega : l.length ≤ k + 1)]
      · have get : l[k]? = some e := by rw [← List.head?_drop, h]; rfl
        have drop : l.drop (k + 1) = rest := by
          rw [← List.drop_drop, h]; rfl
        simp [encList, drop, List.take_add_one, get, List.foldl_append]
  rw [listFold, comp_eval right_eval (comp_eval (g := fun x => Nat.pair x x.unpair.1)
    (fun y => by conv_lhs => rw [← Nat.pair_unpair y]; exact prec_eval Code.eval_id step _ _)
    (pair_eval Code.eval_id left_eval))]
  simp only [Nat.unpair_pair, rounds]
  simp [List.take_of_length_le (length_le_encList l)]

theorem listReverse_eval (l : List Nat) : listReverse.eval (encList l) = Part.some (encList l.reverse) := by
  rw [listReverse, comp_eval (g := fun x => Nat.pair x 0)
    (fun y => by
      conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
      exact listFold_eval (cons_eval left_eval right_eval) _ _)
    (pair_eval Code.eval_id zero_eval)]
  simp only [Nat.unpair_pair, decList_encList]
  congr 1
  suffices h : ∀ (l acc : List Nat), l.foldl (fun a e => Nat.pair (Nat.pair e a).unpair.1
      (Nat.pair e a).unpair.2 + 1) (encList acc) = encList (l.reverse ++ acc) by
    simpa [encList] using h l []
  intro l
  induction l with
  | nil => simp
  | cons e l ih => intro acc; simpa [encList] using ih (e :: acc)

theorem revSuccRange_eval (n : Nat) :
    revSuccRange.eval n = Part.some (encList ((List.range n).map Nat.succ).reverse) := by
  rw [revSuccRange, iterate_eval zero_eval (cons_eval (comp_eval succ_eval recIndex_eval)
    recValue_eval)]
  congr 1
  induction n with
  | zero => rw [precFn_zero]; rfl
  | succ n ih => rw [precFn_succ, ih]; simp [encList, List.range_succ]

theorem listReverse_eval' (y : Nat) :
    listReverse.eval y = Part.some (encList (decList y).reverse) := by
  conv_lhs => rw [← encList_decList y]
  exact listReverse_eval _

theorem succRange_eval (n : Nat) :
    succRange.eval n = Part.some (encList ((List.range n).map Nat.succ)) := by
  rw [succRange, comp_eval listReverse_eval' revSuccRange_eval]
  simp [decList_encList]

theorem revRange_eval (n : Nat) : revRange.eval n = Part.some (encList (List.range n).reverse) := by
  rw [revRange, iterate_eval zero_eval (cons_eval recIndex_eval recValue_eval)]
  congr 1
  induction n with
  | zero => rw [precFn_zero]; rfl
  | succ n ih => rw [precFn_succ, ih]; simp [encList, List.range_succ]

theorem range_eval (n : Nat) : range.eval n = Part.some (encList (List.range n)) := by
  rw [range, comp_eval listReverse_eval' revRange_eval]
  simp [decList_encList]

theorem listFold_any {cs : Code} {g : Nat → Nat} (hg : ∀ x, cs.eval x = Part.some (g x)) (z : Nat) :
    (listFold cs).eval z = Part.some ((decList z.unpair.1).foldl (fun a e => g (Nat.pair e a))
      z.unpair.2) := by
  conv_lhs => rw [← Nat.pair_unpair z, ← encList_decList z.unpair.1]
  exact listFold_eval hg _ _

theorem listMap_eval {cf : Code} {f : Nat → Nat} (hf : ∀ x, cf.eval x = Part.some (f x))
    (l : List Nat) : (listMap cf).eval (encList l) = Part.some (encList (l.map f)) := by
  have step := pair_eval (comp_eval left_eval right_eval)
    (cons_eval (comp_eval hf left_eval) (comp_eval right_eval right_eval))
  rw [listMap, comp_eval listReverse_eval' (comp_eval right_eval (comp_eval (listFold_any step)
    (pair_eval Code.eval_id (pair_eval zero_eval zero_eval))))]
  simp only [Nat.unpair_pair, decList_encList]
  suffices h : ∀ (l : List Nat) (acc : List Nat), (l.foldl (fun a e => Nat.pair a.unpair.1
      (Nat.pair (f e) a.unpair.2 + 1)) (Nat.pair 0 (encList acc))) =
      Nat.pair 0 (encList ((l.map f).reverse ++ acc)) by
    have := h l []
    simp only [List.append_nil] at this
    rw [show (0 : Nat) = encList [] from rfl] at *
    rw [this]
    simp [decList_encList]
  intro l
  induction l with
  | nil => intro acc; simp
  | cons e l ih => intro acc; simpa [encList] using ih (f e :: acc)

theorem listLength_eval (l : List Nat) : listLength.eval (encList l) = Part.some l.length := by
  rw [listLength, comp_eval (listFold_any (comp_eval succ_eval right_eval))
    (pair_eval Code.eval_id zero_eval)]
  simp [decList_encList]

theorem listAppend_eval (a b : List Nat) :
    listAppend.eval (Nat.pair (encList a) (encList b)) = Part.some (encList (a ++ b)) := by
  rw [listAppend, comp_eval (listFold_any (cons_eval left_eval right_eval))
    (pair_eval (comp_eval listReverse_eval' left_eval) right_eval)]
  simp only [Nat.unpair_pair, decList_encList]
  congr 1
  suffices h : ∀ (a acc : List Nat), (a.foldl (fun x e => Nat.pair (Nat.pair e x).unpair.1
      (Nat.pair e x).unpair.2 + 1) (encList acc)) = encList (a.reverse ++ acc) by
    simpa using h a.reverse b
  intro a
  induction a with
  | nil => intro acc; simp
  | cons e a ih => intro acc; simpa [encList] using ih (e :: acc)

theorem prefixOnes_eval (l : List Nat) (k : Nat) :
    prefixOnes.eval (Nat.pair (encList l) k) =
      Part.some (if k ≤ l.length ∧ ∀ e ∈ l.take k, e = 1 then 1 else 0) := by
  have step := pair_eval (comp_eval tail_eval (comp_eval left_eval recValue_eval))
    (call₂_eval mul_eval' (comp_eval right_eval recValue_eval) (comp_eval isZero_eval
      (call₂_eval dist_eval (comp_eval head_eval (comp_eval left_eval recValue_eval))
        (Code.eval_const 1))))
  have base := pair_eval Code.eval_id (Code.eval_const 1)
  let G : Nat → Nat := fun x => Nat.pair (x.unpair.2.unpair.2.unpair.1 - 1).unpair.2
    (x.unpair.2.unpair.2.unpair.2 * (1 - (((x.unpair.2.unpair.2.unpair.1 - 1).unpair.1 - 1) +
      (1 - (x.unpair.2.unpair.2.unpair.1 - 1).unpair.1))))
  have step' : ∀ x, _ = Part.some (G x) := fun x => (step x).trans (by simp [G])
  rw [prefixOnes, comp_eval right_eval (comp_eval (fun y => by
      conv_lhs => rw [← Nat.pair_unpair y]
      exact prec_eval base step' _ _) (pair_eval left_eval right_eval))]
  simp only [Nat.unpair_pair]
  congr 1
  have rounds : ∀ i, precFn (fun x => Nat.pair x 1) G (encList l) i =
      Nat.pair (encList (l.drop i)) (if i ≤ l.length ∧ ∀ e ∈ l.take i, e = 1 then 1 else 0) := by
    intro i
    induction i with
    | zero => rw [precFn_zero]; simp
    | succ i ih =>
      rw [precFn_succ, ih]
      simp only [G, Nat.unpair_pair]
      have hd : (encList (l.drop i) - 1).unpair.1 = l.getD i 0 := by
        rcases h : l.drop i with _ | ⟨e, rest⟩
        · have := congrArg List.length h
          simp at this
          simp [encList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]
        · have get : l[i]? = some e := by rw [← List.head?_drop, h]; rfl
          simp [encList, List.getD_eq_getElem?_getD, get]
      have tl : (encList (l.drop i) - 1).unpair.2 = encList (l.drop (i + 1)) := by
        rcases h : l.drop i with _ | ⟨e, rest⟩
        · have := congrArg List.length h
          simp at this
          simp [encList, List.drop_eq_nil_of_le (by omega : l.length ≤ i + 1)]
        · have drop : l.drop (i + 1) = rest := by rw [← List.drop_drop, h]; rfl
          simp [encList, drop]
      rw [hd, tl]
      congr 1
      have hc : (i + 1 ≤ l.length ∧ ∀ e ∈ l.take (i + 1), e = 1) ↔
          ((i ≤ l.length ∧ ∀ e ∈ l.take i, e = 1) ∧ l.getD i 0 = 1) := by
        by_cases lt : i < l.length
        · have take : l.take (i + 1) = l.take i ++ [l[i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem lt]; rfl
          have getD : l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, lt]
          rw [take, getD]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · intro ⟨_, h⟩
            exact ⟨⟨by omega, fun e he => h e (Or.inl he)⟩, h _ (Or.inr rfl)⟩
          · intro ⟨⟨_, h⟩, h1⟩
            exact ⟨by omega, fun e he => he.elim (h e) (fun h2 => h2 ▸ h1)⟩
        · have getD : l.getD i 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]
          simp only [getD]
          constructor
          · intro ⟨h, _⟩; omega
          · intro ⟨_, h⟩; omega
      have sel : 1 - ((l.getD i 0 - 1) + (1 - l.getD i 0)) = if l.getD i 0 = 1 then 1 else 0 := by
        split <;> omega
      rw [sel]
      by_cases c1 : i ≤ l.length ∧ ∀ e ∈ l.take i, e = 1 <;>
        by_cases c2 : l.getD i 0 = 1 <;> simp only [c1, c2, hc, ite_true, ite_false] <;> simp
  rw [rounds]
  simp

/-- Encode a machine configuration. -/
def encConfig (c : List Nat × List Nat) : Nat := Nat.pair (encList c.1) (encList c.2)

/-- Read a machine configuration. -/
def decConfig (x : Nat) : List Nat × List Nat := (decList x.unpair.1, decList x.unpair.2)

theorem encConfig_decConfig (x : Nat) : encConfig (decConfig x) = x := by
  simp [encConfig, decConfig, encList_decList]

@[simp] theorem decConfig_encConfig (c : List Nat × List Nat) : decConfig (encConfig c) = c := by
  simp [encConfig, decConfig, decList_encList]

section Machine

variable {expand combine : Code} {E C : Nat → List Nat → List Nat}

theorem treeStepCode_eval
    (hexp : ∀ q w, expand.eval (Nat.pair q (encList w)) = Part.some (encList (E q w)))
    (hcomb : ∀ q v, combine.eval (Nat.pair q (encList v)) = Part.some (encList (C q v)))
    (x : Nat) :
    (treeStepCode expand combine).eval x = Part.some (encConfig (treeStep E C (decConfig x))) := by
  have hexp' : ∀ y, expand.eval y = Part.some (encList (E y.unpair.1 (decList y.unpair.2))) := by
    intro y
    conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.2]
    exact hexp _ _
  have hcomb' : ∀ y, combine.eval y = Part.some (encList (C y.unpair.1 (decList y.unpair.2))) := by
    intro y
    conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.2]
    exact hcomb _ _
  obtain ⟨c, rfl⟩ : ∃ c, x = encConfig c := ⟨decConfig x, (encConfig_decConfig x).symm⟩
  have work := left_eval
  have item := comp_eval left_eval (comp_eval pred_eval work)
  have rest := comp_eval right_eval (comp_eval pred_eval work)
  have parity := comp_eval left_eval (comp_eval divMod2_eval item)
  have half := comp_eval right_eval (comp_eval divMod2_eval item)
  refine (ifZero_eval work Code.eval_id (ifZero_eval parity
    (pair_eval (comp_eval hexp' (pair_eval half rest)) right_eval)
    (pair_eval rest (comp_eval hcomb' (pair_eval half right_eval)))) (encConfig c)).trans ?_
  apply congrArg Part.some
  rw [decConfig_encConfig]
  obtain ⟨w, v⟩ := c
  cases w with
  | nil => simp [encConfig, encList, treeStep]
  | cons item w =>
    simp only [encConfig, encList, Nat.unpair_pair, Nat.add_sub_cancel, decList_encList,
      Nat.add_one_ne_zero, ite_false, treeStep]
    by_cases h : item % 2 = 0 <;> simp [h]

theorem treeRunCode_eval
    (hexp : ∀ q w, expand.eval (Nat.pair q (encList w)) = Part.some (encList (E q w)))
    (hcomb : ∀ q v, combine.eval (Nat.pair q (encList v)) = Part.some (encList (C q v)))
    (q t : Nat) :
    (treeRunCode expand combine).eval (Nat.pair q t) =
      Part.some (encConfig ((treeStep E C)^[t] ([2 * q], []))) := by
  have base : ∀ y, ((Code.succ.comp ((call₂ add Code.id Code.id).pair .zero)).pair .zero).eval y =
      Part.some (encConfig ([2 * y], [])) := fun y => by
    rw [pair_eval (comp_eval succ_eval (pair_eval (call₂_eval add_eval' Code.eval_id Code.eval_id)
      zero_eval)) zero_eval]
    simp [encConfig, encList]
    omega
  rw [treeRunCode, prec_eval base (comp_eval (treeStepCode_eval hexp hcomb) recValue_eval)]
  congr 1
  induction t with
  | zero => rw [precFn_zero]; rfl
  | succ t ih =>
    rw [precFn_succ, ih, Function.iterate_succ_apply']
    simp

end Machine

section Semantics

variable {kids : Nat → List Nat} {comb : Nat → List Nat → Nat} {f m : Nat → Nat}

theorem treeStep_run (hf : ∀ q, f q = comb q ((kids q).map f))
    (hm : ∀ q, ∀ c ∈ kids q, m c < m q) (q : Nat) :
    ∀ rest vals, ∃ N, (treeStep (treeExpand kids) (treeCombine kids comb))^[N]
      (2 * q :: rest, vals) = (rest, f q :: vals) := by
  induction q using (measure m).wf.induction with
  | _ q ih =>
    intro rest vals
    have children : ∀ cs : List Nat, (∀ c ∈ cs, m c < m q) → ∀ w vs, ∃ N,
        (treeStep (treeExpand kids) (treeCombine kids comb))^[N] (cs.map (2 * ·) ++ w, vs) =
          (w, (cs.map f).reverse ++ vs) := by
      intro cs
      induction cs with
      | nil => intro _ w vs; exact ⟨0, rfl⟩
      | cons c cs ihs =>
        intro small w vs
        obtain ⟨N₁, h₁⟩ := ih c (small c (List.mem_cons_self ..)) (cs.map (2 * ·) ++ w) vs
        obtain ⟨N₂, h₂⟩ := ihs (fun d hd => small d (List.mem_cons_of_mem _ hd)) w (f c :: vs)
        refine ⟨N₁ + N₂, ?_⟩
        rw [Nat.add_comm, Function.iterate_add_apply]
        simp only [List.map_cons, List.cons_append] at h₁ ⊢
        rw [h₁, h₂]
        simp
    obtain ⟨N, h⟩ := children (kids q) (hm q) ((2 * q + 1) :: rest) vals
    refine ⟨1 + (N + 1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    have first : (treeStep (treeExpand kids) (treeCombine kids comb))^[1] (2 * q :: rest, vals) =
        ((kids q).map (2 * ·) ++ (2 * q + 1) :: rest, vals) := by
      simp [treeStep, treeExpand]
    rw [first, h]
    have last : (2 * q + 1) % 2 ≠ 0 := by omega
    have half : (2 * q + 1) / 2 = q := by omega
    simp only [Function.iterate_one, treeStep, last, half, ite_false, treeCombine]
    have len : ((kids q).map f).reverse.length = (kids q).length := by simp
    rw [← len, List.take_left, List.drop_left, List.reverse_reverse, ← hf]

theorem rfind'_eval_pair {ct : Code} {t : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x))
    (a : Nat) : (Code.rfind' ct).eval (Nat.pair a 0) =
      Nat.rfind (fun n => Part.some (decide (t (Nat.pair a n) = 0)) : Nat →. Bool) := by
  show (Nat.unpaired fun a m => (Nat.rfind fun n => (fun m => decide (m = 0)) <$>
      ct.eval (Nat.pair a (n + m))).map (· + m)) (Nat.pair a 0) = _
  simp only [Nat.unpaired, Nat.unpair_pair, Nat.add_zero, ht]
  have total : ∀ n, ((fun m => decide (m = 0)) <$> Part.some (t (Nat.pair a n)) : Part Bool) =
      Part.some (decide (t (Nat.pair a n) = 0)) := fun n => rfl
  simp only [total]
  exact Part.map_id' (fun _ => rfl) _

theorem comp_some {cf cg : Code} {f : Nat → Nat} {x y : Nat}
    (hf : ∀ z, cf.eval z = Part.some (f z)) (hg : cg.eval x = Part.some y) :
    (cf.comp cg).eval x = Part.some (f y) := by
  show (cg.eval x).bind (fun z => cf.eval z) = _
  rw [hg, Part.bind_some, hf]

theorem encList_eq_zero {l : List Nat} : encList l = 0 ↔ l = [] := by
  cases l <;> simp [encList]

theorem treeStep_nil {E C : Nat → List Nat → List Nat} (vals : List Nat) (n : Nat) :
    (treeStep E C)^[n] ([], vals) = ([], vals) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, show treeStep E C ([], vals) = ([], vals) from rfl, ih]

theorem treeRec_eval {expand combine : Code} (hf : ∀ q, f q = comb q ((kids q).map f))
    (hm : ∀ q, ∀ c ∈ kids q, m c < m q)
    (hexp : ∀ q w, expand.eval (Nat.pair q (encList w)) =
      Part.some (encList (treeExpand kids q w)))
    (hcomb : ∀ q v, combine.eval (Nat.pair q (encList v)) =
      Part.some (encList (treeCombine kids comb q v)))
    (q : Nat) : (treeRec expand combine).eval q = Part.some (f q) := by
  let step := treeStep (treeExpand kids) (treeCombine kids comb)
  have run := treeRunCode_eval hexp hcomb
  obtain ⟨N, hN⟩ := treeStep_run (kids := kids) (comb := comb) hf hm q [] []
  have halted : ∀ x, (Code.left.comp (treeRunCode expand combine)).eval x =
      Part.some (encList (step^[x.unpair.2] ([2 * x.unpair.1], [])).1) := fun x => by
    rw [comp_eval left_eval (g := fun x => encConfig (step^[x.unpair.2] ([2 * x.unpair.1], [])))]
    · simp [encConfig]
    · intro y
      conv_lhs => rw [← Nat.pair_unpair y]
      exact run _ _
  have exists_halt : ∃ n, (step^[n] ([2 * q], [])).1 = [] := ⟨N, by rw [hN]⟩
  let t0 := Nat.find exists_halt
  have time : (Code.rfind' (Code.left.comp (treeRunCode expand combine))).eval (Nat.pair q 0) =
      Part.some t0 := by
    rw [rfind'_eval_pair halted]
    simp only [Nat.unpair_pair]
    apply Part.eq_some_iff.2
    refine (Nat.mem_rfind (p := fun n => Part.some (decide (encList (step^[n] ([2 * q], [])).1 = 0)))).2
      ⟨?_, fun {k} lt => ?_⟩
    · simpa [encList_eq_zero] using Nat.find_spec exists_halt
    · simpa [encList_eq_zero] using Nat.find_min exists_halt lt
  have final : step^[t0] ([2 * q], []) = ([], [f q]) := by
    have spec := Nat.find_spec exists_halt
    have le : t0 ≤ N := Nat.find_min' exists_halt (by rw [hN])
    obtain ⟨vals, hv⟩ : ∃ vals, step^[t0] ([2 * q], []) = ([], vals) :=
      ⟨_, Prod.ext spec rfl⟩
    have := hN
    rw [show N = (N - t0) + t0 by omega, Function.iterate_add_apply, hv, treeStep_nil] at this
    rw [hv, this]
  have timeAt : ((Code.rfind' (Code.left.comp (treeRunCode expand combine))).comp
      (Code.id.pair .zero)).eval q = Part.some t0 := by
    show ((Code.id.pair Code.zero).eval q).bind (fun y => (Code.rfind' _).eval y) = _
    rw [pair_eval Code.eval_id zero_eval q, Part.bind_some, time]
  have pairTime : (Code.id.pair ((Code.rfind' (Code.left.comp (treeRunCode expand combine))).comp
      (Code.id.pair .zero))).eval q = Part.some (Nat.pair q t0) := by
    show Nat.pair <$> Code.id.eval q <*> _ = _
    rw [Code.eval_id, timeAt]
    simp [Seq.seq]
  have outer : ((treeRunCode expand combine).comp (Code.id.pair
      ((Code.rfind' (Code.left.comp (treeRunCode expand combine))).comp
        (Code.id.pair .zero)))).eval q = Part.some (encConfig ([], [f q])) := by
    show ((Code.id.pair _).eval q).bind (fun y => (treeRunCode expand combine).eval y) = _
    rw [pairTime, Part.bind_some, run, final]
  rw [treeRec, comp_some left_eval (comp_some pred_eval (comp_some right_eval outer))]
  simp [encConfig, encList]

end Semantics

end Silmaril.Proofs.Computability.BusyBeaver.PartrecCode
