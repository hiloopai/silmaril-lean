module

public import Silmaril.Logic.Lem.Directives.Linker.Defs

/-! # The explicit parameter prefix of a rank-one field template -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field
open Core Elaboration
variable {n : Nat} {F : Fragment}

def template (xs : List Surface.Name) (rhs : Surface.Expr) := curry (xs.map variablePattern) rhs

structure Input (n : Nat) where
  locals : List String
  ctx : Ctx n locals.length
  result : Ty n

def Input.start (a : Ty n) : Input n := ⟨[], Fin.elim0, a⟩

/-- Consume one arrow per written name, pushing the nearest name last.
Any remaining arrows belong to the original operand's result type. -/
inductive Formals : List Surface.Name → Input n → Input n → Type where
  | done (i) : Formals [] i i
  | bind {x xs ls Γ a b i} : distinct ((x :: xs).map variablePattern) →
      Formals xs ⟨x.val :: ls, Γ.push a, b⟩ i → Formals (x :: xs) ⟨ls, Γ, .arr a b⟩ i

abbrev Input.Code (i : Input n) (F : Fragment) := Term F i.ctx i.result

def Formals.close {xs} {i j : Input n} : Formals xs i j → j.Code F → i.Code F
  | .done _, term => term
  | .bind _ rest, term => .lam (rest.close term)

theorem Formals.lowers {w ns xs rhs} {ps : List String} {i j : Input ps.length}
    (p : Formals xs i j) (u : j.Code w.frag)
    (h : Lowers w ns ps j.locals j.ctx rhs.val j.result u.erase) :
    Lowers w ns ps i.locals i.ctx (template xs rhs).val i.result (p.close u).erase := by
  induction p with
  | done => exact h
  | bind ok _ ih => exact .lam ok ⟨_, none, rfl, rfl, by simp⟩ (ih u h)

def Input.premise {ps : List String} (i : Input ps.length) (ns : Namespace)
    (rhs : Surface.Expr) (b : i.Code F) : DeclPremise F :=
  ⟨ns, ps, i.locals, i.ctx, rhs.val, i.result, b⟩

/-- Keep both the carrier and source grouping of every lambda domain. -/
structure Opened (xs : List Surface.Name) (i : Input n) where
  input : Input n
  formals : Formals xs i input
  keys : Shape.Locals input.ctx
  group : TupleShape.Key input.result

def openFormals : (xs : List Surface.Name) → (i : Input n) →
    Shape.Locals i.ctx → TupleShape.Key i.result → Option (Opened xs i)
  | [], i, keys, group => some ⟨i, .done i, keys, group⟩
  | x :: xs, ⟨ls, Γ, .arr a b⟩, keys, ⟨.arr u v, valid, eq⟩ => do
    if ok : distinct ((x :: xs).map variablePattern) then
      let dom : TupleShape.Key a := ⟨u, (Bool.and_eq_true_iff.mp valid).1, (Ty.arr.inj eq).1⟩
      let cod : TupleShape.Key b := ⟨v, (Bool.and_eq_true_iff.mp valid).2, (Ty.arr.inj eq).2⟩
      let r ← openFormals xs ⟨x.val :: ls, Γ.push a, b⟩ (keys.push a (some dom)) cod
      return ⟨r.input, .bind ok r.formals, r.keys, r.group⟩
    else none
  | _, _, _, _ => none

end Silmaril.Logic.Lem.Directives.Linker.Field
