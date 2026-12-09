module

public import Silmaril.Cerberus.Bmc.CatSmt.Defs
public import Silmaril.Cerberus.Bmc.GuardedSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.CatSmt.Proofs

open Cat Silmaril.Logic.Smt
open FiniteGuarded (TermMatrix and or eval_baseTerms eval_warshall)

abbrev Eval {Γ : List (String × Ty)} {ρ : Model} (t : Term) (b : Bool) : Prop :=
  t.eval Γ ρ = some (.bool b)

private theorem evAnd {Γ : List (String × Ty)} {ρ : Model} {s t : Term} {a b : Bool}
    (hs : Eval (Γ := Γ) (ρ := ρ) s a) (ht : Eval (Γ := Γ) (ρ := ρ) t b) :
    Eval (Γ := Γ) (ρ := ρ) (and s t) (a && b) := by
  simp [Eval, FiniteGuarded.and, Term.eval, Args.eval, Op.apply, bools, hs, ht]

private theorem evOr {Γ : List (String × Ty)} {ρ : Model} {s t : Term} {a b : Bool}
    (hs : Eval (Γ := Γ) (ρ := ρ) s a) (ht : Eval (Γ := Γ) (ρ := ρ) t b) :
    Eval (Γ := Γ) (ρ := ρ) (or s t) (a || b) := by
  simp [Eval, FiniteGuarded.or, Term.eval, Args.eval, Op.apply, bools, hs, ht]

private theorem evNeg {Γ : List (String × Ty)} {ρ : Model} {s : Term} {a : Bool}
    (hs : Eval (Γ := Γ) (ρ := ρ) s a) : Eval (Γ := Γ) (ρ := ρ) (neg s) (!a) := by
  simp [Eval, neg, Term.eval, Args.eval, Op.apply, hs]

private theorem evAny {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    (xs : List α) {f : α → Term} {g : α → Bool}
    (h : ∀ x ∈ xs, Eval (Γ := Γ) (ρ := ρ) (f x) (g x)) :
    Eval (Γ := Γ) (ρ := ρ) (anyTerms (xs.map f)) (xs.any g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    exact evOr h.1 (ih h.2)

private theorem evAll {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    (xs : List α) {f : α → Term} {g : α → Bool}
    (h : ∀ x ∈ xs, Eval (Γ := Γ) (ρ := ρ) (f x) (g x)) :
    Eval (Γ := Γ) (ρ := ρ) (allTerms (xs.map f)) (xs.all g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    exact evAnd h.1 (ih h.2)

theorem eval_any_all_iff {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    (xs : List α) (terms : α → List Term)
    (h : ∀ x ∈ xs, ∀ t ∈ terms x, ∃ b, t.eval Γ ρ = some (.bool b)) :
    (anyTerms (xs.map fun x => allTerms (terms x))).eval Γ ρ = some (.bool true) ↔
      ∃ x ∈ xs, ∀ t ∈ terms x, t.eval Γ ρ = some (.bool true) := by
  let test := fun t : Term => t.eval Γ ρ == some (.bool true)
  have branch (x : α) (hx : x ∈ xs) :
      (allTerms (terms x)).eval Γ ρ = some (.bool ((terms x).all test)) := by
    have hall := evAll (Γ := Γ) (ρ := ρ) (terms x) (f := id) (g := test) (fun t ht => by
      obtain ⟨v, hv⟩ := h x hx t ht
      cases v <;> simp [Eval, test, hv])
    simpa only [List.map_id] using hall
  rw [evAny (Γ := Γ) (ρ := ρ) xs (f := fun x => allTerms (terms x))
    (g := fun x => (terms x).all test) branch]
  simp only [Option.some.injEq, Val.bool.injEq, List.any_eq_true, List.all_eq_true, test, beq_iff_eq]

private theorem evalBaseSet {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) (s : BaseSet) (a : Fin n) :
    Eval (Γ := Γ) (ρ := ρ) (ι.baseSet s a) (η.baseSet s a) := by
  cases s <;> first | rfl | exact evOr (h.set .r a) (h.set .w a) | exact h.set _ a

private theorem evalBaseRel {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) (r : BaseRel) (a b : Fin n) :
    Eval (Γ := Γ) (ρ := ρ) (ι.baseRel r a b) (η.baseRel r a b) := by
  cases r <;> first | rfl | exact h.rel _ _ _ | exact evAnd rfl (h.rel _ a a)

theorem evalSet {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) (s : SetExpr) (a : Fin n) :
    Eval (Γ := Γ) (ρ := ρ) (setTerm ι a s) (s.eval η a) := by
  induction s with
  | base s => exact evalBaseSet h s a
  | union _ _ hl hr => exact evOr hl hr
  | inter _ _ hl hr => exact evAnd hl hr
  | diff _ _ hl hr => exact evAnd hl (evNeg hr)
  | compl _ hs => exact evNeg hs

abbrev CellEval {n : Nat} (Γ : List (String × Ty)) (ρ : Model)
    (ts : TermMatrix n) (rs : Matrix n) : Prop := ∀ a b, Eval (Γ := Γ) (ρ := ρ) (ts a b) (rs a b)

theorem evalSimple {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) {ts : α → TermMatrix n} {rs : α → Matrix n}
    (href : ∀ x, CellEval Γ ρ (ts x) (rs x)) (e : SimpleExpr α) :
    CellEval Γ ρ (simpleTerms ι ts e) (e.eval η rs) := by
  induction e with
  | prim r => exact evalBaseRel h r
  | ref x => exact href x
  | inv _ ih => exact fun a b => ih b a
  | union _ _ hl hr => exact fun a b => evOr (hl a b) (hr a b)
  | inter _ _ hl hr => exact fun a b => evAnd (hl a b) (hr a b)
  | seq _ _ hl hr => exact fun a b => evAny (vertices n) fun k _ => evAnd (evAnd (h.active k) (hl a k)) (hr k b)
  | diff _ _ hl hr => exact fun a b => evAnd (hl a b) (evNeg (hr a b))
  | identity s => exact fun a _ => evAnd rfl (evalSet h s a)
  | prod l r => exact fun a b => evAnd (evalSet h l a) (evalSet h r b)
  | optional _ ih => exact fun a b => evOr (ih a b) rfl

theorem evalGuard {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) {ts : TermMatrix n} {rs : Matrix n}
    (hr : CellEval Γ ρ ts rs) : CellEval Γ ρ (FiniteGuarded.baseTerms ι.active ts) (rs.guard η.active) :=
  eval_baseTerms ι.active ts η.active rs h.active hr

private theorem evalPlus {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    {ts : TermMatrix n} {rs : Matrix n} (hr : CellEval Γ ρ ts rs) :
    CellEval Γ ρ (FiniteGuarded.warshallTerms ts) rs.plus := by
  rw [← GuardedSmt.boolWarshall_eq_plus]
  exact eval_warshall ts rs hr

theorem evalExpr {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) {ts : α → TermMatrix n} {rs : α → Matrix n}
    (href : ∀ x, CellEval Γ ρ (ts x) (rs x)) (e : Expr α) : CellEval Γ ρ (exprTerms ι ts e) (e.eval η rs) := by
  cases e with
  | simple e => exact evalGuard h (evalSimple h href e)
  | plus e => exact evalPlus (evalGuard h (evalSimple h href e))
  | star e => exact fun a b => evOr (evAnd (h.active a) rfl) (evalPlus (evalGuard h (evalSimple h href e)) a b)

theorem evalBinding {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) {ts : α → TermMatrix n} {rs : α → Matrix n}
    (href : ∀ x, CellEval Γ ρ (ts x) (rs x)) (e : Expr α) :
    CellEval Γ ρ (bindingTerms ι ts e) (e.evalBinding η rs) := by
  intro a b
  simp only [bindingTerms, Expr.evalBinding, tabulate_apply]
  exact evAnd (evAnd (evalSet h _ a) (evalSet h _ b)) (evalExpr h href _ a b)

theorem evalCheck {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {ts : TermMatrix n} {rs : Matrix n}
    (hr : CellEval Γ ρ ts rs) (k : CheckKind) : Eval (Γ := Γ) (ρ := ρ) (checkTerm k ts) (k.test rs) := by
  cases k with
  | empty => exact evAll (vertices n) fun a _ => evAll (vertices n) fun b _ => evNeg (hr a b)
  | irreflexive => exact evAll (vertices n) fun a _ => evNeg (hr a a)
  | acyclic => exact evAll (vertices n) fun a _ => evNeg (evalPlus hr a a)

end Silmaril.Cerberus.Bmc.CatSmt.Proofs
