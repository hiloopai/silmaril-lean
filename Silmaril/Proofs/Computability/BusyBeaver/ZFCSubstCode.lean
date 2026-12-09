module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Defs
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC.SubstCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode
open Silmaril.Computability.BusyBeaver.ZFC.SubstCode
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

private def kids (q : Nat) : List Nat :=
  let code := q.unpair.1
  let t := code % 32
  let P := code / 32
  if t = 4 then [Nat.pair P q.unpair.2]
  else if 5 ≤ t ∧ t ≤ 8 then [Nat.pair P.unpair.1 q.unpair.2, Nat.pair P.unpair.2 q.unpair.2]
  else if t = 9 ∨ t = 10 then [Nat.pair P (encList (0 :: (decList q.unpair.2).map Nat.succ))]
  else []

private def nodeE (t p : Nat) : Nat := 32 * p + t + 1

private def two (t a b : Nat) : Nat := if a = 0 then 0 else if b = 0 then 0 else nodeE t (Nat.pair (a - 1) (b - 1))

private def one (t a : Nat) : Nat := if a = 0 then 0 else nodeE t (a - 1)

private def comb (q : Nat) (rs : List Nat) : Nat :=
  let code := q.unpair.1
  let t := code % 32
  let P := code / 32
  let imgs := decList q.unpair.2
  if t = 1 then (if P = 0 then code + 1 else 0)
  else if t = 2 ∨ t = 3 then
    two t (Encodable.encode imgs[P.unpair.1]?) (Encodable.encode imgs[P.unpair.2]?)
  else if t = 4 ∨ t = 9 ∨ t = 10 then one t (rs.reverse.getD 0 0)
  else if 5 ≤ t ∧ t ≤ 8 then two t (rs.reverse.getD 1 0) (rs.reverse.getD 0 0)
  else 0

private def F (q : Nat) : Nat := Encodable.encode (substCode (decList q.unpair.2) q.unpair.1)

private theorem const_eval (k x : Nat) : (Code.const k).eval x = Part.some k := Code.eval_const k x

private theorem formula_eval (x : Nat) : formula.eval x = Part.some x.unpair.1.unpair.1 :=
  comp_eval left_eval left_eval x
private theorem images_eval (x : Nat) : images.eval x = Part.some x.unpair.1.unpair.2 :=
  comp_eval right_eval left_eval x
private theorem tag_eval (x : Nat) : tag.eval x = Part.some (x.unpair.1.unpair.1 % 32) := by
  rw [tag, comp_eval left_eval (comp_eval divMod32_eval formula_eval)]; simp
private theorem payload_eval (x : Nat) : payload.eval x = Part.some (x.unpair.1.unpair.1 / 32) := by
  rw [payload, comp_eval right_eval (comp_eval divMod32_eval formula_eval)]; simp
private theorem first_eval (x : Nat) :
    first.eval x = Part.some (x.unpair.1.unpair.1 / 32).unpair.1 :=
  comp_eval left_eval payload_eval x
private theorem second_eval (x : Nat) :
    second.eval x = Part.some (x.unpair.1.unpair.1 / 32).unpair.2 :=
  comp_eval right_eval payload_eval x
private theorem tagIs_eval (k x : Nat) : (tagIs k).eval x =
    Part.some ((x.unpair.1.unpair.1 % 32 - k) + (k - x.unpair.1.unpair.1 % 32)) := by
  rw [tagIs, call₂_eval dist_eval tag_eval (const_eval k)]; simp
private theorem evalItem_eval {cc : Code} {c : Nat → Nat} (hc : ∀ x, cc.eval x = Part.some (c x))
    (x : Nat) : (evalItem cc).eval x = Part.some (2 * c x) := by
  rw [evalItem, call₂_eval add_eval' hc hc]; simp; omega
private theorem combineItem_eval (x : Nat) :
    combineItem.eval x = Part.some (2 * x.unpair.1 + 1) :=
  comp_eval succ_eval (evalItem_eval left_eval) x

private theorem expand_eval (q : Nat) (w : List Nat) :
    expand.eval (Nat.pair q (encList w)) = Part.some (encList (treeExpand kids q w)) := by
  have push := cons_eval combineItem_eval right_eval
  have unary := cons_eval (evalItem_eval (pair_eval payload_eval images_eval)) push
  have binary := cons_eval (evalItem_eval (pair_eval first_eval images_eval))
    (cons_eval (evalItem_eval (pair_eval second_eval images_eval)) push)
  have binder := cons_eval (evalItem_eval (pair_eval payload_eval
    (cons_eval zero_eval (comp_eval listMapSucc_eval' images_eval)))) push
  rw [expand, unaryPush, binaryPush, binderPush, stack, ifZero_eval (tagIs_eval 4) unary <|
    ifZero_eval (tagIs_eval 5) binary <|
    ifZero_eval (tagIs_eval 6) binary <| ifZero_eval (tagIs_eval 7) binary <|
    ifZero_eval (tagIs_eval 8) binary <| ifZero_eval (tagIs_eval 9) binder <|
    ifZero_eval (tagIs_eval 10) binder push]
  apply congrArg Part.some
  simp only [Nat.unpair_pair, treeExpand, kids]
  have tagBound : q.unpair.1 % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize q.unpair.1 % 32 = t at tagBound ⊢
  interval_cases t <;> simp [encList]

private theorem node_eval {cp : Code} {p : Nat → Nat} (hp : ∀ x, cp.eval x = Part.some (p x))
    (x : Nat) : (node cp).eval x = Part.some (nodeE (x.unpair.1.unpair.1 % 32) (p x)) := by
  rw [node, comp_eval succ_eval (call₂_eval add_eval' (call₂_eval mul_eval' (const_eval 32) hp)
    tag_eval)]
  simp [nodeE]

private theorem node₂_eval {ca cb : Code} {a b : Nat → Nat} (ha : ∀ x, ca.eval x = Part.some (a x))
    (hb : ∀ x, cb.eval x = Part.some (b x)) (x : Nat) :
    (node₂ ca cb).eval x = Part.some (two (x.unpair.1.unpair.1 % 32) (a x) (b x)) := by
  rw [node₂, ifZero_eval ha zero_eval (ifZero_eval hb zero_eval
    (node_eval (pair_eval (comp_eval pred_eval ha) (comp_eval pred_eval hb))))]
  rfl

private theorem node₁_eval {ca : Code} {a : Nat → Nat} (ha : ∀ x, ca.eval x = Part.some (a x))
    (x : Nat) : (node₁ ca).eval x = Part.some (one (x.unpair.1.unpair.1 % 32) (a x)) := by
  rw [node₁, ifZero_eval ha zero_eval (node_eval (comp_eval pred_eval ha))]
  rfl

private theorem listGet_any (y : Nat) :
    listGet.eval y = Part.some (Encodable.encode (decList y.unpair.1)[y.unpair.2]?) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
  exact listGet_eval _ _

private theorem head_list (v : List Nat) : (encList v - 1).unpair.1 = v.getD 0 0 := by
  cases v <;> simp [encList]

private theorem tail_list (v : List Nat) : (encList v - 1).unpair.2 = encList v.tail := by
  cases v <;> simp [encList]

private theorem combine_eval (q : Nat) (v : List Nat) :
    combine.eval (Nat.pair q (encList v)) = Part.some (encList (treeCombine kids comb q v)) := by
  have bot := cons_eval (ifZero_eval payload_eval (comp_eval succ_eval formula_eval) zero_eval)
    right_eval
  have atom := cons_eval (node₂_eval (comp_eval listGet_any (pair_eval images_eval first_eval))
    (comp_eval listGet_any (pair_eval images_eval second_eval))) right_eval
  have unary := cons_eval (node₁_eval (comp_eval head_eval right_eval))
    (comp_eval tail_eval right_eval)
  have binary := cons_eval (node₂_eval (comp_eval head_eval (comp_eval tail_eval right_eval))
    (comp_eval head_eval right_eval)) (comp_eval tail_eval (comp_eval tail_eval right_eval))
  have other := cons_eval zero_eval right_eval
  rw [Silmaril.Computability.BusyBeaver.ZFC.SubstCode.combine, botResult, atomResult, unaryResult, binaryResult, stack,
    ifZero_eval (tagIs_eval 1) bot <| ifZero_eval (tagIs_eval 2) atom <|
    ifZero_eval (tagIs_eval 3) atom <| ifZero_eval (tagIs_eval 4) unary <|
    ifZero_eval (tagIs_eval 5) binary <| ifZero_eval (tagIs_eval 6) binary <|
    ifZero_eval (tagIs_eval 7) binary <| ifZero_eval (tagIs_eval 8) binary <|
    ifZero_eval (tagIs_eval 9) unary <| ifZero_eval (tagIs_eval 10) unary other]
  apply congrArg Part.some
  simp only [Nat.unpair_pair, treeCombine, kids, comb, head_list, tail_list]
  have tagBound : q.unpair.1 % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize q.unpair.1 % 32 = t at tagBound ⊢
  rcases v with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> interval_cases t <;> simp [encList]

private theorem children_lt (query child : Nat × List Nat)
    (member : child ∈ substChildren query) : child.1 < query.1 := by
  obtain ⟨code, imgs⟩ := query
  by_cases zero : code = 0
  · subst code
    simp [substChildren] at member
  have payload := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
  have left := (Nat.unpair_left_le (code / 32)).trans_lt payload
  have right := (Nat.unpair_right_le (code / 32)).trans_lt payload
  simp only [substChildren] at member
  split at member
  · simpa [List.mem_singleton.mp member] using payload
  · split at member
    · rcases List.mem_cons.mp member with same | last
      · simpa [same] using left
      · simpa [List.mem_singleton.mp last] using right
    · split at member
      · simpa [List.mem_singleton.mp member] using payload
      · simp at member

private theorem substQuery_step (query : Nat × List Nat) :
    substQuery query = substResult query ((substChildren query).map substQuery) := by
  rw [substQuery]
  congr 1
  apply List.map_congr_left
  intro child member
  simp [children_lt query child member]

private theorem F_pair (c : Nat) (imgs : List Nat) :
    F (Nat.pair c (encList imgs)) = Encodable.encode (substQuery (c, imgs)) := by
  simp [F, substCode]

private theorem two_opt (A B : Option Nat) (t : Nat) :
    Encodable.encode (A.bind fun x => B.map fun y => 32 * Nat.pair x y + t) =
      if Encodable.encode A = 0 then 0 else if Encodable.encode B = 0 then 0 else
        32 * Nat.pair (Encodable.encode A - 1) (Encodable.encode B - 1) + t + 1 := by
  cases A <;> cases B <;> simp

private theorem one_opt' (A : Option Nat) (t : Nat) :
    Encodable.encode (A.map (substNode t)) =
      if Encodable.encode A = 0 then 0 else 32 * (Encodable.encode A - 1) + t + 1 := by
  cases A <;> simp [substNode]

private theorem F_eq (q : Nat) : F q = comb q ((kids q).map F) := by
  have hq : q = Nat.pair q.unpair.1 (encList (decList q.unpair.2)) := by
    rw [encList_decList, Nat.pair_unpair]
  generalize q.unpair.1 = code at hq
  generalize decList q.unpair.2 = imgs at hq
  subst hq
  rw [F_pair, substQuery_step]
  simp only [kids, comb, Nat.unpair_pair, decList_encList, substChildren, substResult,
    liftImages]
  have tagBound : code % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize code % 32 = t at tagBound ⊢
  interval_cases t
  all_goals simp only [List.map_cons, List.map_nil, F_pair, two, one, nodeE, Nat.reduceEqDiff,
    ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getD_cons_zero, List.getD_cons_succ, two_opt, or_false, or_self,
    or_true, Nat.reduceLeDiff, and_true, and_false,
    substNode]
  all_goals first | rfl | exact one_opt' _ _ | (split <;> simp)

private theorem kids_lt (q c : Nat) (member : c ∈ kids q) : c.unpair.1 < q.unpair.1 := by
  simp only [kids] at member
  by_cases zero : q.unpair.1 = 0
  · simp [zero] at member
  have payload := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
  have left := (Nat.unpair_left_le (q.unpair.1 / 32)).trans_lt payload
  have right := (Nat.unpair_right_le (q.unpair.1 / 32)).trans_lt payload
  split at member
  · simp only [List.mem_singleton] at member; subst member; simpa using payload
  · split at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h <;> subst h <;> simpa
    · split at member
      · simp only [List.mem_singleton] at member; subst member; simpa using payload
      · simp at member

theorem subst_eval (code : Nat) (images : List Nat) :
    Silmaril.Computability.BusyBeaver.ZFC.SubstCode.subst.eval (Nat.pair code (encList images)) =
      Part.some (Encodable.encode (substCode images code)) := by
  rw [Silmaril.Computability.BusyBeaver.ZFC.SubstCode.subst,
    treeRec_eval (m := fun q => q.unpair.1) F_eq kids_lt expand_eval combine_eval, F_pair]
  rfl

private theorem subst_any (y : Nat) : Silmaril.Computability.BusyBeaver.ZFC.SubstCode.subst.eval y =
    Part.some (Encodable.encode (substCode (decList y.unpair.2) y.unpair.1)) := by
  conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.2]
  exact subst_eval _ _

theorem weaken_eval (scope code : Nat) :
    Silmaril.Computability.BusyBeaver.ZFC.SubstCode.weaken.eval (Nat.pair scope code) =
      Part.some (Encodable.encode (weakenCode scope code)) := by
  rw [Silmaril.Computability.BusyBeaver.ZFC.SubstCode.weaken,
    comp_eval subst_any (pair_eval right_eval (comp_eval succRange_eval left_eval))]
  simp [weakenCode]

private theorem weaken_any (y : Nat) : Silmaril.Computability.BusyBeaver.ZFC.SubstCode.weaken.eval y =
    Part.some (Encodable.encode (weakenCode y.unpair.1 y.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair y]
  exact weaken_eval _ _

theorem instantiate_eval (scope index body : Nat) :
    Silmaril.Computability.BusyBeaver.ZFC.SubstCode.instantiate.eval
      (Nat.pair scope (Nat.pair index body)) =
      Part.some (Encodable.encode (instantiateCode scope index body)) := by
  rw [Silmaril.Computability.BusyBeaver.ZFC.SubstCode.instantiate,
    ifZero_eval (call₂_eval sub_eval' left_eval (comp_eval left_eval right_eval)) zero_eval
      (comp_eval subst_any (pair_eval (comp_eval right_eval right_eval)
        (cons_eval (comp_eval left_eval right_eval) (comp_eval range_eval left_eval))))]
  simp only [Nat.unpair_pair, instantiateCode]
  by_cases h : index < scope
  · have h' : scope - index ≠ 0 := by omega
    simp only [h, h', ite_true, ite_false]
    rw [show Nat.pair index (encList (List.range scope)) + 1 = encList (index :: List.range scope)
      from rfl, decList_encList]
  · have h' : scope - index = 0 := by omega
    simp [h, h']

theorem weakenContext_eval (scope : Nat) (context : List Nat) :
    Silmaril.Computability.BusyBeaver.ZFC.SubstCode.weakenContext.eval
      (Nat.pair scope (encList context)) =
      Part.some (encOptList (weakenContext scope context)) := by
  have w := comp_eval weaken_any (pair_eval (comp_eval left_eval right_eval) left_eval)
  have step := fun y => ifZero_eval (comp_eval right_eval right_eval) right_eval
    (pair_eval (comp_eval left_eval right_eval) (ifZero_eval w zero_eval
      (comp_eval succ_eval (cons_eval (comp_eval pred_eval w)
        (comp_eval pred_eval (comp_eval right_eval right_eval)))))) y
  rw [Silmaril.Computability.BusyBeaver.ZFC.SubstCode.weakenContext, weakenContextStep,
    comp_eval right_eval (comp_eval (g := fun y => Nat.pair (encList (decList y.unpair.2).reverse)
      (Nat.pair y.unpair.1 1)) (fun y => by
        conv_lhs => rw [← Nat.pair_unpair y, ← encList_decList y.unpair.1]
        exact listFold_eval step _ _)
      (pair_eval (comp_eval listReverse_eval' right_eval)
        (pair_eval left_eval (Code.eval_const 1))))]
  simp only [Nat.unpair_pair, decList_encList, List.foldl_reverse]
  congr 1
  suffices h : ∀ ctx : List Nat, List.foldr (fun e a => (if a.unpair.2 = 0 then a else
      Nat.pair a.unpair.1 (if Encodable.encode (weakenCode a.unpair.1 e) = 0 then 0 else
        Nat.pair (Encodable.encode (weakenCode a.unpair.1 e) - 1) (a.unpair.2 - 1) + 1 + 1)))
      (Nat.pair scope 1) ctx = Nat.pair scope (encOptList (weakenContext scope ctx)) by
    rw [h context]
    simp
  intro ctx
  induction ctx with
  | nil => rfl
  | cons e ctx ih =>
    rw [List.foldr_cons, ih]
    simp only [Nat.unpair_pair]
    have unfold : Silmaril.Logic.Halting.ZFC.Certificates.Godel.weakenContext scope (e :: ctx) =
        (weakenCode scope e).bind fun r => (Silmaril.Logic.Halting.ZFC.Certificates.Godel.weakenContext scope ctx).map (List.cons r) := rfl
    rw [unfold]
    rcases Silmaril.Logic.Halting.ZFC.Certificates.Godel.weakenContext scope ctx with _ | l
    · simp [encOptList]
    · rcases hw : weakenCode scope e with _ | r
      · simp [encOptList]
      · simp [encOptList, encList]

end Silmaril.Proofs.Computability.BusyBeaver.ZFC.SubstCode
