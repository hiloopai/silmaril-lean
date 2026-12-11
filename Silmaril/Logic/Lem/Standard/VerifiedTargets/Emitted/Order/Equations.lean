module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Constructors

/-! # Constructor equations for the emitted ordering eliminators -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order

open Core ToIsabelle.Basic.Order

abbrev X (D : TypeModel) := @Val 0 D Fin.elim0 ord
variable {D : TypeModel} (e : X D ≃ carrier.{0}.val) (read : Instances D fragment)

def ctors : List (Ref fragment 0) := [ref (.tag .lt), ref (.tag .eq), ref (.tag .gt)]

def inject (o : carrier.{0}.val) : X D := read (ref (.tag o.down))

theorem inject_eq (h : ∀ x ∈ ctors, read.agrees (model e) x) : inject read = e.symm := by
  funext o
  exact h (ref (.tag o.down)) (by rcases o with ⟨_ | _ | _⟩ <;> simp [ctors])

def byConstructor (x : Ref fragment 0)
    (inspect : @Val _ D Fin.elim0 x.type ↪ (X D → Bool → Bool → Bool → Bool))
    (src : ∀ o, inspect (x.eval (model e) Fin.elim0) (e.symm o) = fun l m g => caseOrdering l m g o) :
    Equation (read.agrees (model e)) :=
  Equation.byCases e read (model e) x ctors (inject read) (inject_eq e read) inspect
    (fun _ o l m g => caseOrdering l m g o) src

def casesStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .cases) (Function.Embedding.refl _)
    (fun o => congrArg (fun a l m g => caseOrdering l m g a) (e.apply_symm_apply o))

def firstStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .first) (Function.Embedding.refl _)
    (fun o => congrArg (fun a l m g => caseOrdering l m g a) (e.apply_symm_apply o))

def lastStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .last)
    ⟨fun f x l m g => f l m g x, fun _ _ h =>
      funext fun l => funext fun m => funext fun g => funext fun x => congrFun (congrFun (congrFun (congrFun h x) l) m) g⟩
    (fun o => congrArg (fun a l m g => caseOrdering l m g a) (e.apply_symm_apply o))

def base := ref .both :: ctors

def steps (isa : Bool) : List (Equation (read.agrees (model e))) :=
  [casesStep e read, if isa then lastStep e read else firstStep e read]

theorem covers (isa : Bool) : Equation.check Ground.symbolEq base (steps e read isa) (table isa).instances := by
  cases isa <;> rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
