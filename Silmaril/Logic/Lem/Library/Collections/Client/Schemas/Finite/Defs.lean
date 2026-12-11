module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Comparison

/-! # Finite natural-set predicates and their linked definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite
open Core Elaboration Literals Equations Enumeration
open Standard.VerifiedTargets.Emitted.Comparison (Match)

variable {w : World} (h : Carriers w.types)

def Contents (t : SetTerm w) (xs : List Nat) : Prop :=
  h.elts nums Var (value t) = {x | x ∈ xs}

abbrev Full (w : World) := @Sugar.Full w.types _ w.runtime
abbrev oneTy := Ty.bool.arr (Var.arr Pred)
abbrev memberTy := Ty.bool.arr (Var.arr (Pred.arr .bool))

variable (L : LogicLib w)

def one (k : Codec w) (Q : Full w) : Body w.frag ⟨1, oneTy⟩ :=
  letI := w.types
  .lam (.lam (.app k.write (L.setLiteral (.full Q) [.var 0])))

def negative (u : Symbol w .member) : Body w.frag ⟨1, memberTy⟩ :=
  letI := w.types
  .lam (.lam (.lam (L.neg (lem_app% (inst u) [.var 2, .var 1, .var 0]))))

abbrev One (k : Codec w) (Q : Full w) := Match ["Set","singleton"] (one L k Q)
abbrev Negative (u : Symbol w .member) := Match ["Set","NIN"] (negative L u)

def singleton {k : Codec w} {Q : Full w} (f : One L k Q) (z : Closed w .bool) (x : Closed w .nat) : SetTerm w :=
  lem_app% (Term.global ⟨_, f.sym, fun _ => .nat⟩) [z, x]

def notMember {u : Symbol w .member} (f : Negative L u) (z : Closed w .bool) (x : Closed w .nat) (s : SetTerm w) : Closed w .bool :=
  lem_app% (Term.global ⟨_, f.sym, fun _ => .nat⟩) [z, x, s]

def proper (u : Symbol w .proper) (z : Closed w .bool) (s t : SetTerm w) : Closed w .bool :=
  lem_app% ((ref u .nat).term rfl) [z, s, t]

def combine (op : Binary) : Symbol w op.op → Closed w .bool → SetTerm w → SetTerm w → SetTerm w :=
  match op with
  | .union => union
  | .inter => fun u z s t => lem_app% ((ref u .nat).term rfl) [z, s, t]
  | .diff => fun u z s t => lem_app% ((ref u .nat).term rfl) [z, s, t]

def combineLists (op : Binary) (xs ys : List Nat) : List Nat :=
  match op with
  | .union => xs ++ ys
  | .inter => xs.filter (· ∈ ys)
  | .diff => xs.filter (· ∉ ys)

abbrev predTy := Sugar.setTy Var
abbrev scopedTy (out : Ty 1) := Ty.bool.arr (predTy.arr (Pred.arr out))
abbrev scope := ((Ctx.push Fin.elim0 .bool).push predTy).push Pred

variable (k : Codec w) (Q : Full w)

def domain : @Sugar.Domain w.types _ _ _ w.runtime scope Var :=
  letI := w.types
  .set (.full Q) (.app k.read (.var 0))

/-- Keep the fallback branch of the compiled variable binder. -/
def bindValue {n d : Nat} {Γ : Ctx n d} {a u : Ty n} (no : Term w.frag Γ a) (body : Term w.frag (Γ.push u) a) :
    Term w.frag Γ (u.arr a) :=
  letI := w.types
  lem_app% (.lam (.lam (.lam (Pattern.branch L.data (.bool true) (.app (.var 1) (.var 0)) (.var 2))))) [no, .lam body]

def quantified (all : Bool) : Body w.frag ⟨1, scopedTy .bool⟩ :=
  letI := w.types
  let d := domain k Q
  .lam (.lam (.lam (.app (if all then d.every L else d.someWhere L)
    (bindValue L (.bool all) (.app (.var 2) (.var 0))))))

def filtering : Body w.frag ⟨1, scopedTy Pred⟩ :=
  letI := w.types
  let branch : Term w.frag (scope.push Var) predTy :=
    Pattern.branch L.data (.app (.var 2) (.var 0))
      (L.setLiteral (.full Q) [.var 0]) (L.setLiteral (.full Q) [])
  .lam (.lam (.lam (.app k.write ((domain k Q).union L
    (bindValue L (.lam (.bool false)) branch)))))

def quantKey (all : Bool) : Key := ["Set", if all then "all" else "any"]
abbrev Quantified (all : Bool) := Match (quantKey all) (quantified L k Q all)
abbrev Filter := Match ["Set","filter"] (filtering L k Q)

def Quantifies {α : Type} (all : Bool) (P : α → Bool) (s : Set α) : Prop :=
  if all then ∀ x ∈ s, P x = true else ∃ x ∈ s, P x = true

def threshold (op : Closed w (Basic.cmpTy .nat)) (x : Closed w .nat) : Closed w (Sugar.setTy .nat) :=
  lem_app% (.lam (.lam (.lam (lem_app% (Term.var 2) [.var 0, .var 1])))) [op, x]

def full? (w : World) (key : Key) : Option (Full w) := do
  let some body := w.bodyAt key | none
  (ToHOL.refs body.expansion.2).findSome? fun c => Recursion.Ranked.full w ⟨_, c.sym, fun _ => .bool⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite
