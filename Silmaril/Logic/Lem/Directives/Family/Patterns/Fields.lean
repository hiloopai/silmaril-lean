module

public import Silmaril.Logic.Lem.Directives.Family.Patterns.Defs
public import Silmaril.Logic.Lem.Datatype.Operators.Thms
public import Silmaril.Logic.Lem.Pattern.Thms
public import Silmaril.Logic.Lem.Core.Library.Thms

/-! # Terms for the existing datatype payload convention -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Fields
open Core Indreln.Binders
variable {n k d : Nat} {F : Fragment} {Γ : Ctx n d} {a : Ty n}

def tuple (ops : Hom Data.fragment F) : {k : Nat} → (ts : Ctx n k) →
    (∀ j, Term F Γ (ts j)) → Term F Γ (Datatype.Payload.type ts)
  | 0, _, _ => .bool false
  | 1, _, xs => xs 0
  | _+2, ts, xs => .app (.app ((Data.pair (ts 0) _).map ops) (xs 0))
      (tuple ops (Fin.tail ts) (fun j => xs j.succ))

def applyTuple (ops : Hom Data.fragment F) : {k : Nat} → (ts : Ctx n k) →
    Term F Γ (Ty.arrows ts a) → Term F Γ (Datatype.Payload.type ts) → Term F Γ a
  | 0, _, f, _ => f
  | 1, _, f, x => .app f x
  | _+2, ts, f, x =>
    let b := Datatype.Payload.type (Fin.tail ts)
    applyTuple ops (Fin.tail ts) (.app f (.app ((Data.fst (ts 0) b).map ops) x))
      (.app ((Data.snd (ts 0) b).map ops) x)

def pack (ops : Hom Data.fragment F) (ts : Ctx n k) :
    Pattern.Closed F (Ty.arrows ts (Datatype.Payload.type ts)) :=
  Classes.abstractArgs ts (tuple ops ts fun j => rename (inner _ ts) (.var j))

def build (ops : Hom Data.fragment F) (ts : Ctx n k) (ctor : Pattern.Closed F (Ty.arrows ts a)) :
    Pattern.Closed F (.arr (Datatype.Payload.type ts) a) :=
  .lam (applyTuple ops ts (rename (fun j => j.elim0) ctor) (.var 0))

end Silmaril.Logic.Lem.Directives.Family.Fields
