module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Named.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Defs
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC.NamedCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode
open Silmaril.Computability.BusyBeaver.ZFC.NamedCode
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

/-- Read an encoded image. -/
def decodeOpt (e : Nat) : Option Nat := if e = 0 then none else some (e - 1)

@[simp] theorem encode_decodeOpt (e : Nat) : Encodable.encode (decodeOpt e) = e := by
  unfold decodeOpt
  split
  · simp_all
  · simp; omega

@[simp] theorem decodeOpt_encode (o : Option Nat) : decodeOpt (Encodable.encode o) = o := by
  cases o <;> simp [decodeOpt]

/-- The image update of the bind code, entry by entry. -/
def bindEntry (name j e : Nat) : Nat := if j = name then 1 else if e = 0 then 0 else e + 1

/-- The bind code's output from position `j`. -/
def bindFrom (name : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | j, e :: l => bindEntry name j e :: bindFrom name (j + 1) l

theorem bindFrom_get (name : Nat) (l : List Nat) (j i : Nat) :
    (bindFrom name j l)[i]? = l[i]?.map (bindEntry name (j + i)) := by
  induction l generalizing j i with
  | nil => simp [bindFrom]
  | cons e l ih =>
    cases i with
    | zero => simp [bindFrom]
    | succ i => simp only [bindFrom, List.getElem?_cons_succ, ih]; congr 2; omega

private theorem bind_spec (l : List Nat) (name : Nat) :
    (bindAssignment (l.map decodeOpt) name).map Encodable.encode =
      bindFrom name 0 l := by
  apply List.ext_getElem?
  intro i
  simp only [bindAssignment, List.getElem?_map, bindFrom_get, Nat.zero_add]
  by_cases h : i < l.length
  · by_cases same : name = i
    · subst same
      simp [h, bindEntry]
    · rw [List.getElem?_set_ne same]
      simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some]
      unfold bindEntry decodeOpt
      by_cases z : l[i] = 0
      · simp [z, Ne.symm same]
      · simp [z, Ne.symm same]
        omega
  · simp [h]

private theorem const_eval (k x : Nat) : (Code.const k).eval x = Part.some k := Code.eval_const k x

private theorem bind_fold (name : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ j acc e, f (Nat.pair (Nat.pair name j) (encList acc)) e =
      Nat.pair (Nat.pair name (j + 1)) (encList (bindEntry name j e :: acc))) :
    ∀ (l : List Nat) (j : Nat) (acc : List Nat), l.foldl f (Nat.pair (Nat.pair name j) (encList acc)) =
      Nat.pair (Nat.pair name (j + l.length)) (encList ((bindFrom name j l).reverse ++ acc)) := by
  intro l
  induction l with
  | nil => intro j acc; simp [bindFrom]
  | cons e l ih =>
    intro j acc
    rw [List.foldl_cons, hf, ih]
    simp only [bindFrom, List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 2
    omega

theorem bindImages_eval (l : List Nat) (name : Nat) :
    bindImages.eval (Nat.pair (encList l) name) = Part.some (encList (bindFrom name 0 l)) := by
  have nm := comp_eval left_eval (comp_eval left_eval right_eval)
  have ix := comp_eval right_eval (comp_eval left_eval right_eval)
  have step := pair_eval (pair_eval nm (comp_eval succ_eval ix))
    (cons_eval (ifZero_eval (call₂_eval dist_eval ix nm) (const_eval 1)
      (ifZero_eval left_eval zero_eval (comp_eval succ_eval left_eval)))
      (comp_eval right_eval right_eval))
  have fold : ∀ z, (listFold bindStep).eval z = Part.some ((decList z.unpair.1).foldl _ z.unpair.2) :=
    fun z => by
      conv_lhs => rw [← Nat.pair_unpair z, ← encList_decList z.unpair.1]
      exact listFold_eval step _ _
  rw [bindImages, comp_eval listReverse_eval' (comp_eval right_eval (comp_eval fold
    (pair_eval left_eval (pair_eval (pair_eval right_eval zero_eval) zero_eval))))]
  simp only [Nat.unpair_pair, decList_encList]
  rw [show Nat.pair (Nat.pair name 0) 0 = Nat.pair (Nat.pair name 0) (encList []) from rfl,
    bind_fold name _ ?hf l 0 []]
  · simp [decList_encList]
  · intro j acc e
    simp only [Nat.unpair_pair, encList, bindEntry]
    by_cases h : j = name
    · subst h; simp
    · simp [h]
      omega

private def imgsOf (x : Nat) : List (Option Nat) := (decList x.unpair.2).map decodeOpt

private def kids (x : Nat) : List Nat :=
  let code := x.unpair.1
  let t := code % 32
  let P := code / 32
  if t = 3 then [Nat.pair P x.unpair.2]
  else if 4 ≤ t ∧ t ≤ 7 then [Nat.pair P.unpair.1 x.unpair.2, Nat.pair P.unpair.2 x.unpair.2]
  else if t = 8 ∨ t = 9 then
    [Nat.pair P.unpair.2 (encList (bindFrom P.unpair.1 0 (decList x.unpair.2)))]
  else []

private def node1 (t a : Nat) : Nat := if a = 0 then 0 else 32 * (a - 1) + t + 1

private def node2 (t a b : Nat) : Nat :=
  if a = 0 then 0 else if b = 0 then 0 else 32 * Nat.pair (a - 1) (b - 1) + t + 1

private def comb (x : Nat) (rs : List Nat) : Nat :=
  let code := x.unpair.1
  let t := code % 32
  let P := code / 32
  let raw := decList x.unpair.2
  let r := rs.reverse
  if t = 1 ∨ t = 2 then
    (if raw.length ≤ P.unpair.1 then 0 else if raw.length ≤ P.unpair.2 then 0 else
      Nat.pair (encList [P.unpair.1, P.unpair.2])
        (node2 (t + 1) (Encodable.encode raw[P.unpair.1]? - 1)
          (Encodable.encode raw[P.unpair.2]? - 1)) + 1)
  else if t = 3 then
    (if r.getD 0 0 = 0 then 0 else
      Nat.pair (r.getD 0 0 - 1).unpair.1 (node1 4 (r.getD 0 0 - 1).unpair.2) + 1)
  else if 4 ≤ t ∧ t ≤ 7 then
    (if r.getD 1 0 = 0 then 0 else if r.getD 0 0 = 0 then 0 else
      Nat.pair (encList (decList (r.getD 1 0 - 1).unpair.1 ++ decList (r.getD 0 0 - 1).unpair.1))
        (node2 (t + 1) (r.getD 1 0 - 1).unpair.2 (r.getD 0 0 - 1).unpair.2) + 1)
  else if t = 8 ∨ t = 9 then
    (if raw.length ≤ P.unpair.1 then 0 else if r.getD 0 0 = 0 then 0 else
      Nat.pair (encList (decList (r.getD 0 0 - 1).unpair.1 ++ [P.unpair.1]))
        (node1 (t + 1) (r.getD 0 0 - 1).unpair.2) + 1)
  else 0

private def F (x : Nat) : Nat := encSummary (summarizeNamed (imgsOf x) x.unpair.1)

private theorem tag_eval (x : Nat) : tag.eval x = Part.some (x.unpair.1.unpair.1 % 32) := by
  rw [tag, Silmaril.Computability.BusyBeaver.ZFC.RuleCode.tagOf, formula, query, comp_eval left_eval (comp_eval divMod32_eval
    (comp_eval left_eval left_eval))]; simp
private theorem payload_eval (x : Nat) : payload.eval x = Part.some (x.unpair.1.unpair.1 / 32) := by
  rw [payload, Silmaril.Computability.BusyBeaver.ZFC.RuleCode.payloadOf, formula, query, comp_eval right_eval (comp_eval divMod32_eval
    (comp_eval left_eval left_eval))]; simp
private theorem images_eval (x : Nat) : images.eval x = Part.some x.unpair.1.unpair.2 :=
  comp_eval right_eval left_eval x
private theorem first_eval (x : Nat) :
    first.eval x = Part.some (x.unpair.1.unpair.1 / 32).unpair.1 := comp_eval left_eval payload_eval x
private theorem second_eval (x : Nat) :
    second.eval x = Part.some (x.unpair.1.unpair.1 / 32).unpair.2 := comp_eval right_eval payload_eval x
private theorem tagIs_eval (k x : Nat) : (tagIs k).eval x =
    Part.some ((x.unpair.1.unpair.1 % 32 - k) + (k - x.unpair.1.unpair.1 % 32)) := by
  rw [tagIs, call₂_eval dist_eval tag_eval (const_eval k)]; simp
private theorem evalItem_eval {cc : Code} {c : Nat → Nat} (hc : ∀ x, cc.eval x = Part.some (c x))
    (x : Nat) : (evalItem cc).eval x = Part.some (2 * c x) := by
  rw [evalItem, call₂_eval add_eval' hc hc]; simp; omega
private theorem combineItem_eval (x : Nat) :
    combineItem.eval x = Part.some (2 * x.unpair.1 + 1) :=
  comp_eval succ_eval (evalItem_eval left_eval) x
private theorem bind_any (y : Nat) : bindImages.eval y =
    Part.some (encList (bindFrom y.unpair.2 0 (decList y.unpair.1))) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
  exact bindImages_eval _ _

private theorem expand_eval (q : Nat) (w : List Nat) :
    expand.eval (Nat.pair q (encList w)) = Part.some (encList (treeExpand kids q w)) := by
  have push := cons_eval combineItem_eval right_eval
  have unary := cons_eval (evalItem_eval (pair_eval payload_eval images_eval)) push
  have binary := cons_eval (evalItem_eval (pair_eval first_eval images_eval))
    (cons_eval (evalItem_eval (pair_eval second_eval images_eval)) push)
  have binder := cons_eval (evalItem_eval (pair_eval second_eval
    (comp_eval bind_any (pair_eval images_eval first_eval)))) push
  rw [expand, unaryPush, binaryPush, binderPush, stack, ifZero_eval (tagIs_eval 3) unary <|
    ifZero_eval (tagIs_eval 4) binary <| ifZero_eval (tagIs_eval 5) binary <|
    ifZero_eval (tagIs_eval 6) binary <| ifZero_eval (tagIs_eval 7) binary <|
    ifZero_eval (tagIs_eval 8) binder <| ifZero_eval (tagIs_eval 9) binder push]
  apply congrArg Part.some
  simp only [Nat.unpair_pair, treeExpand, kids]
  have tagBound : q.unpair.1 % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize q.unpair.1 % 32 = t at tagBound ⊢
  interval_cases t <;> simp [encList]

private theorem head_list (v : List Nat) : (encList v - 1).unpair.1 = v.getD 0 0 := by
  cases v <;> simp [encList]

private theorem tail_list (v : List Nat) : (encList v - 1).unpair.2 = encList v.tail := by
  cases v <;> simp [encList]

private theorem node₁_eval {ct ca : Code} {t a : Nat → Nat} (ht : ∀ x, ct.eval x = Part.some (t x))
    (ha : ∀ x, ca.eval x = Part.some (a x)) (x : Nat) :
    (node₁ ct ca).eval x = Part.some (node1 (t x) (a x)) := by
  rw [node₁, ifZero_eval ha zero_eval (comp_eval succ_eval (call₂_eval add_eval'
    (call₂_eval mul_eval' (const_eval 32) (comp_eval pred_eval ha)) ht))]
  simp [node1]

private theorem node₂_eval {ct ca cb : Code} {t a b : Nat → Nat}
    (ht : ∀ x, ct.eval x = Part.some (t x)) (ha : ∀ x, ca.eval x = Part.some (a x))
    (hb : ∀ x, cb.eval x = Part.some (b x)) (x : Nat) :
    (node₂ ct ca cb).eval x = Part.some (node2 (t x) (a x) (b x)) := by
  rw [node₂, ifZero_eval ha zero_eval (ifZero_eval hb zero_eval (comp_eval succ_eval
    (call₂_eval add_eval' (call₂_eval mul_eval' (const_eval 32)
      (pair_eval (comp_eval pred_eval ha) (comp_eval pred_eval hb))) ht)))]
  simp [node2]

private theorem length_any (y : Nat) : listLength.eval y = Part.some (decList y).length := by
  have := listLength_eval (decList y)
  rwa [encList_decList] at this

private theorem get_any (y : Nat) :
    listGet.eval y = Part.some (Encodable.encode (decList y.unpair.1)[y.unpair.2]?) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
  exact listGet_eval _ _

private theorem append_any (y : Nat) :
    listAppend.eval y = Part.some (encList (decList y.unpair.1 ++ decList y.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1, ← encList_decList y.unpair.2]
  exact listAppend_eval _ _

private theorem decList_single (a : Nat) : decList (Nat.pair a 0 + 1) = [a] := decList_encList [a]

private theorem combine_eval (q : Nat) (v : List Nat) :
    combine.eval (Nat.pair q (encList v)) = Part.some (encList (treeCombine kids comb q v)) := by
  have len := comp_eval length_any images_eval
  have img := fun {ci : Code} {i : Nat → Nat} (hi : ∀ x, ci.eval x = Part.some (i x)) =>
    comp_eval pred_eval (comp_eval get_any (pair_eval images_eval hi))
  have stk := right_eval
  have c := comp_eval head_eval stk
  have a := comp_eval head_eval (comp_eval tail_eval stk)
  have tag1 := comp_eval succ_eval tag_eval
  have atom := cons_eval (ifZero_eval (call₂_eval sub_eval' len first_eval) zero_eval
    (ifZero_eval (call₂_eval sub_eval' len second_eval) zero_eval (comp_eval succ_eval
      (pair_eval (cons_eval first_eval (cons_eval second_eval zero_eval))
        (node₂_eval tag1 (img first_eval) (img second_eval)))))) stk
  have unary := cons_eval (ifZero_eval c zero_eval (comp_eval succ_eval (pair_eval
    (comp_eval left_eval (comp_eval pred_eval c))
    (node₁_eval (const_eval 4) (comp_eval right_eval (comp_eval pred_eval c))))))
    (comp_eval tail_eval stk)
  have binary := cons_eval (ifZero_eval a zero_eval (ifZero_eval c zero_eval (comp_eval succ_eval
    (pair_eval (comp_eval append_any (pair_eval (comp_eval left_eval (comp_eval pred_eval a))
      (comp_eval left_eval (comp_eval pred_eval c))))
      (node₂_eval tag1 (comp_eval right_eval (comp_eval pred_eval a))
        (comp_eval right_eval (comp_eval pred_eval c)))))))
    (comp_eval tail_eval (comp_eval tail_eval stk))
  have binder := cons_eval (ifZero_eval (call₂_eval sub_eval' len first_eval) zero_eval
    (ifZero_eval c zero_eval (comp_eval succ_eval (pair_eval
      (comp_eval append_any (pair_eval (comp_eval left_eval (comp_eval pred_eval c))
        (cons_eval first_eval zero_eval)))
      (node₁_eval tag1 (comp_eval right_eval (comp_eval pred_eval c)))))))
    (comp_eval tail_eval stk)
  have other := cons_eval zero_eval stk
  simp only [Silmaril.Computability.BusyBeaver.ZFC.NamedCode.combine, atomResult, unaryResult,
    binaryResult, binderResult, stack, length, image]
  rw [ifZero_eval (tagIs_eval 1) atom <| ifZero_eval (tagIs_eval 2) atom <|
    ifZero_eval (tagIs_eval 3) unary <| ifZero_eval (tagIs_eval 4) binary <|
    ifZero_eval (tagIs_eval 5) binary <| ifZero_eval (tagIs_eval 6) binary <|
    ifZero_eval (tagIs_eval 7) binary <| ifZero_eval (tagIs_eval 8) binder <|
    ifZero_eval (tagIs_eval 9) binder other]
  apply congrArg Part.some
  simp only [Nat.unpair_pair, treeCombine, kids, comb, head_list, tail_list]
  obtain ⟨t, ht⟩ : ∃ t, q.unpair.1 % 32 = t := ⟨_, rfl⟩
  have tagBound : t < 32 := ht ▸ Nat.mod_lt _ (by decide)
  simp only [ht]
  rcases v with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> interval_cases t <;>
    simp [encList, Nat.sub_eq_zero_iff_le, decList_single]

private theorem namedChildren_lt (query child : NamedQuery) (member : child ∈ namedChildren query) :
    child.1 < query.1 := by
  obtain ⟨code, images⟩ := query
  by_cases zero : code = 0
  · subst code
    simp [namedChildren] at member
  have payload := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
  have left := (Nat.unpair_left_le (code / 32)).trans_lt payload
  have right := (Nat.unpair_right_le (code / 32)).trans_lt payload
  simp only [namedChildren] at member
  split at member
  · simpa [List.mem_singleton.mp member] using payload
  · split at member
    · rcases List.mem_cons.mp member with same | last
      · simpa [same] using left
      · simpa [List.mem_singleton.mp last] using right
    · split at member
      · simpa [List.mem_singleton.mp member] using right
      · simp at member

private theorem summarizeQuery_step (query : NamedQuery) :
    summarizeQuery query = namedResult query ((namedChildren query).map summarizeQuery) := by
  rw [summarizeQuery]
  congr 1
  apply List.map_congr_left
  intro child member
  simp [namedChildren_lt query child member]

private theorem enc_some (ns : List Nat) (o : Option Nat) :
    encSummary (some (ns, o)) = Nat.pair (encList ns) (Encodable.encode o) + 1 := rfl

private theorem unary_enc (S : Option NamedSummary) : encSummary (namedUnary 4 S) =
    if encSummary S = 0 then 0 else
      Nat.pair (encSummary S - 1).unpair.1 (node1 4 (encSummary S - 1).unpair.2) + 1 := by
  rcases S with _ | ⟨ns, _ | o⟩ <;> simp [namedUnary, encSummary, node1, scopedNode]

private theorem binary_enc (t : Nat) (A B : Option NamedSummary) : encSummary (namedBinary t A B) =
    if encSummary A = 0 then 0 else if encSummary B = 0 then 0 else
      Nat.pair (encList (decList (encSummary A - 1).unpair.1 ++ decList (encSummary B - 1).unpair.1))
        (node2 t (encSummary A - 1).unpair.2 (encSummary B - 1).unpair.2) + 1 := by
  rcases A with _ | ⟨ns, _ | o⟩ <;> rcases B with _ | ⟨ms, _ | p⟩ <;>
    simp [namedBinary, encSummary, node2, scopedNode, decList_encList]

private theorem binder_enc (t : Nat) (imgs : List (Option Nat)) (name : Nat) (S : Option NamedSummary) :
    encSummary (namedBinder t imgs name S) =
    if imgs.length ≤ name then 0 else if encSummary S = 0 then 0 else
      Nat.pair (encList (decList (encSummary S - 1).unpair.1 ++ [name]))
        (node1 t (encSummary S - 1).unpair.2) + 1 := by
  by_cases h : imgs.length ≤ name
  · simp [namedBinder, h, show ¬ name < imgs.length by omega, encSummary]
  · have h' : name < imgs.length := by omega
    rcases S with _ | ⟨ns, _ | o⟩ <;>
      simp [namedBinder, h, h', encSummary, node1, scopedNode, decList_encList]

private theorem image_enc (raw : List Nat) (i : Nat) :
    Encodable.encode ((raw.map decodeOpt).getD i none) = Encodable.encode raw[i]? - 1 := by
  rcases h : raw[i]? with _ | e
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

private theorem atom_enc (t : Nat) (raw : List Nat) (x y : Nat) :
    encSummary (namedAtom t (raw.map decodeOpt) x y) =
    if raw.length ≤ x then 0 else if raw.length ≤ y then 0 else
      Nat.pair (encList [x, y]) (node2 t (Encodable.encode raw[x]? - 1)
        (Encodable.encode raw[y]? - 1)) + 1 := by
  rw [← image_enc, ← image_enc]
  by_cases hx : raw.length ≤ x
  · simp [namedAtom, hx, show ¬ x < raw.length by omega, encSummary]
  · by_cases hy : raw.length ≤ y
    · simp [namedAtom, hx, hy, show ¬ y < raw.length by omega, encSummary]
    · simp only [namedAtom, List.length_map, show x < raw.length by omega,
        show y < raw.length by omega, and_self, ite_true, hx, hy, ite_false, encSummary]
      rcases (raw.map decodeOpt).getD x none with _ | a <;>
        rcases (raw.map decodeOpt).getD y none with _ | b <;> simp [node2, scopedNode]

private theorem bindFrom_decode (raw : List Nat) (name : Nat) :
    (bindFrom name 0 raw).map decodeOpt = bindAssignment (raw.map decodeOpt) name := by
  rw [← bind_spec, List.map_map]
  conv_rhs => rw [← List.map_id (bindAssignment _ _)]
  apply List.map_congr_left
  intro o _
  simp

private theorem F_pair (c : Nat) (raw : List Nat) :
    F (Nat.pair c (encList raw)) = encSummary (summarizeQuery (c, raw.map decodeOpt)) := by
  simp [F, imgsOf, summarizeNamed, decList_encList]

private theorem F_eq (x : Nat) : F x = comb x ((kids x).map F) := by
  have hx : x = Nat.pair x.unpair.1 (encList (decList x.unpair.2)) := by
    rw [encList_decList, Nat.pair_unpair]
  generalize x.unpair.1 = code at hx
  generalize decList x.unpair.2 = raw at hx
  subst hx
  rw [F_pair, summarizeQuery_step]
  simp only [kids, comb, Nat.unpair_pair, decList_encList, namedChildren, namedResult]
  obtain ⟨t, ht⟩ : ∃ t, code % 32 = t := ⟨_, rfl⟩
  have tagBound : t < 32 := ht ▸ Nat.mod_lt _ (by decide)
  simp only [ht]
  interval_cases t
  all_goals simp only [List.map_cons, List.map_nil, F_pair, bindFrom_decode, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
    Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceAdd, ↓reduceIte, or_false, or_self,
    or_true, and_true, and_false]
  all_goals try rw [atom_enc]
  all_goals try rw [unary_enc]
  all_goals try rw [binary_enc]
  all_goals try rw [binder_enc]
  all_goals try simp only [List.length_map]
  all_goals rfl

private theorem kids_lt (x c : Nat) (member : c ∈ kids x) : c.unpair.1 < x.unpair.1 := by
  simp only [kids] at member
  by_cases zero : x.unpair.1 = 0
  · simp [zero] at member
  have payload := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
  have left := (Nat.unpair_left_le (x.unpair.1 / 32)).trans_lt payload
  have right := (Nat.unpair_right_le (x.unpair.1 / 32)).trans_lt payload
  split at member
  · simp only [List.mem_singleton] at member; subst member; simpa using payload
  · split at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h <;> subst h <;> simpa
    · split at member
      · simp only [List.mem_singleton] at member; subst member; simpa using right
      · simp at member

theorem summarize_eval (code : Nat) (images : List (Option Nat)) :
    summarize.eval (Nat.pair code (encList (images.map Encodable.encode))) =
      Part.some (encSummary (summarizeNamed images code)) := by
  rw [summarize, treeRec_eval (m := fun q => q.unpair.1) F_eq kids_lt expand_eval combine_eval,
    F_pair, List.map_map]
  congr 2
  simp [summarizeNamed, Function.comp_def]

theorem summarize_any (x : Nat) : summarize.eval x = Part.some (encSummary
    (summarizeNamed ((decList x.unpair.2).map fun e => if e = 0 then none else some (e - 1))
      x.unpair.1)) := by
  rw [summarize, treeRec_eval (m := fun q => q.unpair.1) F_eq kids_lt expand_eval combine_eval]
  rfl

end Silmaril.Proofs.Computability.BusyBeaver.ZFC.NamedCode
