module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.BinderComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.InfixComplete

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private abbrev ExpAssign (ts : Array Token) := Assignment ts (Full ts)

private theorem assign_lt {x} (h : ExpAssign ts i x j) : i < j := by
  cases h with | field hp _ he => have := hp.covers.choose_spec.1; have := (expr_covers he).1; omega

private theorem record_end {j} (h : SymbolAt ts j ";" ∨ SymbolAt ts j "|>") : ExprEnd ts j := by
  rcases h with h | h <;> exact expr_end_symbol h (by decide) (by decide)

private theorem assign_read {read n x} (ih : NestedExpr ts read n)
    (h : ExpAssign ts i x j) (hn : j-i ≤ n) (he : ExprEnd ts j) :
    ¬ SymbolAt ts i "|>" ∧ Reads (assignment (read 1 true)) ts i x j := by
  cases h with
  | field hp heq hx =>
    have hi := hp.covers.choose_spec.1
    have hv := full_read ih hx (by omega) he
    have hh := path_complete hp (in_bounds heq.choose_spec) (excludes heq.choose_spec (by simp))
    refine ⟨at_exclude ?_,?_⟩
    · rcases name_first hp.choose_spec.1 with ⟨_,he⟩ | he <;> simp [he]
    · rw [Reads,assignment,run_bind_ok hh,run_bind_ok (expect_yes heq),run_bind_ok hv]
      rfl

private theorem update_read {read n x k xs} (ih : NestedExpr ts read n)
    (hx : ExprSyntax ts (.op 5 false) i x k) (hw : SymbolAt ts k "with")
    (hs : Semis ts (ExpAssign ts) (k+1) xs j) (hne : xs ≠ []) (he : SymbolAt ts j "|>") (hn : j-i ≤ n) :
    Reads (recordExpr read) ts i (.record (some x) xs) (j+1) := by
  have hle := semis_le hs (fun _ _ _ => assign_lt)
  have hi := hx.covers.1
  have hf := expr_end_symbol hw (by decide) (by decide)
  have hv := ih _ _ _ _ _ hx (by omega) false id hf.1
    (fun _ _ _ ho => Nat.lt_trans (hf.2 _ _ _ ho) (by decide)) (fun _ => hf.2)
  have ht := semis_read (empty := false) (p := assignment (read 1 true)) hs (fun _ => hne) he (by simp)
    (fun _ _ _ => assign_lt) (fun _ _ _ hx ha hb he => assign_read ih hx (by omega) (record_end he))
  simp only [Reads,recordExpr,run_bind_ok hv,run_bind_ok (accept_yes hw),↓reduceIte,run_bind_ok ht,
    run_bind_ok (expect_yes he)]
  rfl

private theorem record_read {read n xs} (ih : NestedExpr ts read n)
    (hs : Semis ts (ExpAssign ts) i xs j) (hne : xs ≠ []) (he : SymbolAt ts j "|>") (hn : j-i ≤ n) :
    Reads (recordExpr read) ts i (.record none xs) (j+1) := by
  obtain ⟨_,ys,k,rfl,_,hk,_,hx,_,hh,ht⟩ := semi_items (p := assignment (read 1 true)) hs hne he
    (by simp) (fun _ _ _ => assign_lt) (fun _ _ _ hx ha hb he => assign_read ih hx (by omega) (record_end he))
  have htail : Reads (semiTail "|>" (assignment (read 1 true))) ts k ys j :=
    ht [] (ts.size-k) (by have := in_bounds he.choose_spec; omega)
  cases hx with
  | field hp heq hx =>
    obtain ⟨_,hc⟩ := hp.covers
    have := hc.1
    have := (expr_covers hx).1
    have hg : ExprSyntax ts (.op 5 false) _ _ _ :=
      .op (.app (.app (.field (.ident hp hc (excludes heq.choose_spec (by simp))))))
    have eqOp : OperatorAt ts _ ⟨heq.choose,"="⟩ 4 false := ⟨heq.choose_spec,by rfl⟩
    have hh' := right_stop eqOp (left_compatible eqOp)
    have hv := ih _ _ _ _ _ hg (by omega) false id (operator_end eqOp) hh' (by simp)
    have hy := full_read ih hx (by omega) (record_end hh)
    have hw := excludes (op := "with") heq.choose_spec (by simp)
    simp only [Reads,recordExpr,run_bind_ok hv,run_bind_ok (accept_no hw),Bool.false_eq_true,↓reduceIte,
      run_bind_ok (expect_yes heq),run_bind_ok hy,run_bind_ok htail,run_bind_ok (expect_yes he)]
    rfl

private abbrev closeColl (l : Bool) := if l then "]" else "}"

private theorem close_end {l} (h : SymbolAt ts j (closeColl l)) : ExprEnd ts j :=
  expr_end_symbol h (by cases l <;> decide) (by cases l <;> decide)

private theorem close_excluded {l x} (h : Full ts i x j) : ¬ SymbolAt ts i (closeColl l) :=
  expr_excludes h (by cases l <;> rfl) (by cases l <;> rfl)

private theorem coll_read {read n l xs} (ih : NestedExpr ts read n)
    (hs : Semis ts (Full ts) i xs j) (he : SymbolAt ts j (closeColl l)) (hn : j-i ≤ n) :
    Reads (collection (read 1 true) l) ts i ((if l then ExprNode.list else .set) xs) (j+1) := by
  by_cases hne : xs = []
  · subst xs
    cases hs
    rw [Reads,collection,run_bind_ok (accept_yes he)]
    rfl
  obtain ⟨x,ys,k,rfl,_,hk,hne,hx,hv,hh,ht⟩ := semi_items (p := read 1 true) hs hne he
    (by cases l <;> simp [closeColl]) (fun _ _ _ hx => (expr_covers hx).1) (by
      intro _ _ _ hx ha hb he
      refine ⟨close_excluded hx,full_read ih hx (by omega) ?_⟩
      rcases he with he | he
      · exact expr_end_symbol he (by decide) (by decide)
      · exact close_end he)
  have htail : Reads (semiTail (closeColl l) (read 1 true)) ts k ys j :=
    ht [] (ts.size-k) (by have := in_bounds he.choose_spec; omega)
  have hb : ¬ SymbolAt ts k "|" := by
    rcases hh with hh | hh <;> exact excludes hh.choose_spec (by cases l <;> simp [closeColl])
  unfold closeColl at he hne htail
  simp only [Reads,collection,run_bind_ok (accept_no hne),Bool.false_eq_true,↓reduceIte,run_bind_ok hv,
    run_bind_ok (accept_no hb),pure_bind,run_bind_ok htail,run_bind_ok (expect_yes he)]
  rfl

private theorem comp_read {read n l x a b bs y} (ih : NestedExpr ts read n)
    (hx : Full ts i x a) (hb : SymbolAt ts a "|") (hq : SymbolAt ts (a+1) "forall")
    (hne : bs ≠ []) (hs : Series Eq (QuantBinder ts) (a+2) bs b) (hb' : SymbolAt ts b "|")
    (hy : Full ts (b+1) y j) (he : SymbolAt ts j (closeColl l)) (hn : j-i ≤ n) :
    Reads (collection (read 1 true) l) ts i (.comprehension l x bs y) (j+1) := by
  have := (expr_covers hx).1
  have := (expr_covers hy).1
  have := binders_le hs
  have hv := full_read ih hx (by omega) (expr_end_symbol hb (by decide) (by decide))
  have hm := binders_read ih hs hne (by omega) hb' (by simp)
  have hd := test_no (excludes (op := ".") hb'.choose_spec (by simp))
  have hr := full_read ih hy (by omega) (close_end he)
  have hi := close_excluded (l := l) hx
  unfold closeColl at he hi
  simp only [Reads,collection,run_bind_ok (accept_no hi),Bool.false_eq_true,↓reduceIte,run_bind_ok hv,
    run_bind_ok (accept_yes hb),comprehension,bind_assoc,run_bind_ok current_run,run_bind_ok (accept_yes hq),
    run_bind_ok hm,run_bind_ok hd,Bool.and_false,run_bind_ok (expect_yes hb'),run_bind_ok hr,pure_bind,
    run_bind_ok (expect_yes he)]
  rfl

private theorem starts_forall {x} (h : Full ts i x j) (hq : SymbolAt ts i "forall") :
    ∃ a b bs e, At ts i (.sym "forall") a ∧ bs ≠ [] ∧ Series Eq (QuantBinder ts) (i+1) bs b ∧
    SymbolAt ts b "." ∧ Full ts (b+1) e j ∧ x = ⟨⟨a.start,e.span.stop⟩,.quant true bs e⟩ := by
  have ht := here_at hq.choose_spec
  cases h with
  | op h =>
    cases h with
    | app h => have := expr_first h; rw [ht] at this; contradiction
    | bin _ _ hx _ => have := expr_first (.op hx); rw [ht] at this; simp [First,FieldFirst] at this
    | ext h =>
      cases h with
      | ite ha | lambda ha | letIn ha => have := (here_at ha).symm.trans ht; simp at this
      | @quant all _ _ _ _ _ _ ha hne hs hd hx =>
        cases all
        · have := (here_at ha).symm.trans ht; simp at this
        · exact ⟨_,_,_,_,ha,hne,hs,hd,hx,rfl⟩

private theorem set_read {read n x a y} (ih : NestedExpr ts read n)
    (hx : Full ts i x a) (hb : SymbolAt ts a "|") (hy : Full ts (a+1) y j)
    (he : SymbolAt ts j "}") (hn : j-i ≤ n) :
    Reads (collection (read 1 true) false) ts i (.comprehension false x [] y) (j+1) := by
  have := (expr_covers hx).1
  have := (expr_covers hy).1
  have hv := full_read ih hx (by omega) (expr_end_symbol hb (by decide) (by decide))
  have hi : ¬ SymbolAt ts i "}" := close_excluded (l := false) hx
  have hf := close_end (l := false) he
  simp only [Reads,collection,Bool.false_eq_true,↓reduceIte,run_bind_ok (accept_no hi),run_bind_ok hv,
    run_bind_ok (accept_yes hb),comprehension,bind_assoc,run_bind_ok current_run]
  by_cases hq : SymbolAt ts (a+1) "forall"
  · obtain ⟨_,_,_,_,⟨_,ht⟩,hne,hs,hd,hx,rfl⟩ := starts_forall hy hq
    have := binders_le hs
    have := (expr_covers hx).1
    have hm := binders_read ih hs hne (by omega) hd (by simp)
    have hr := full_read ih hx (by omega) hf
    simp only [run_bind_ok (accept_yes hq),↓reduceIte,bind_assoc,run_bind_ok hm,run_bind_ok (test_yes hd),
      Bool.not_false,Bool.true_and,run_bind_ok next_run,run_bind_ok hr,ht,Option.getD_some,
      run_bind_ok (finish_last (expr_covers hx) _ _),pure_bind,run_bind_ok (expect_yes he)]
    rfl
  · have hr := full_read ih hy (by omega) hf
    simp only [run_bind_ok (accept_no hq),Bool.false_eq_true,↓reduceIte,bind_assoc,run_bind_ok hr,
      pure_bind,run_bind_ok (expect_yes he)]
    rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
