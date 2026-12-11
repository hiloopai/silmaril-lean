module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Defs
public import Silmaril.Logic.Lem.Library.Scalar.Defs

/-! # Deciding equality of the actual nominal witness arguments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Datatype

namespace Direct
variable {H : Header} {G : Datatype.Group H} {V : H.Atom → Type}

/-- Only fields occurring in the group need equality. Other atoms
may denote functions. -/
def Comparable (V : H.Atom → Type) : Field H → Type
  | .atom a => DecidableEq (V a)
  | .member _ => Unit
  | _ => Empty

@[instance_reducible] def compare (eqs : ∀ i c j, Comparable V (G.field i c j)) :
    {s : Field H} → Comparable V s → (x y : G.Tree V s) → Decidable (x = y)
  | _, eq, .atom _ a, .atom _ b =>
    letI : DecidableEq _ := eq
    decidable_of_iff (a = b) ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
  | _, _, .node i c xs, .node _ d ys =>
    if e : c = d then by
      subst d
      letI (j : G.Slot i c) := compare eqs (eqs i c j) (xs j) (ys j)
      exact decidable_of_iff (∀ j, xs j = ys j) ⟨fun h => by rw [funext h], fun h => by cases h; intro; rfl⟩
    else isFalse (by intro h; cases h; contradiction)
  | _, no, .pair .., _ => no.elim
  | _, no, .many .., _ => no.elim
termination_by structural _ _ x _ => x
end Direct

abbrev Old := {old : List TypeCtor // Indreln.Source.Examples.stringCtor ∈ old}

def group (old : Old) : Datatype.Group (header old.val) :=
  let name : Datatype.Field (header old.val) :=
    .atom ⟨.named Indreln.Source.Examples.stringCtor Fin.elim0 Fin.elim0, old.property, fun j => j.elim0⟩
  ⟨fun _ => .variant ["T_var", "T_lam", "T_app"] fun c =>
    if c.val = 0 then ⟨1, fun _ => name⟩
    else if c.val = 1 then ⟨2, fun j => if j.val = 0 then name else .member 0⟩
    else ⟨2, fun _ => .member 0⟩⟩

def schema (old : Old) : Datatype.Adapter.Schema := ⟨_, group old⟩

abbrev Value (T : TypeModel) := @Val _ T Fin.elim0 tm

variable {T : TypeModel} (scalars : Library.Scalar.Realizes T) (old : Old)

include scalars in
theorem strings : @Val _ T Fin.elim0 str = List UInt8 := by
  unfold Val str Indreln.Source.Examples.str Ty.denote
  rw [scalars Indreln.Source.Examples.stringCtor (by decide)]
  rfl

abbrev V := (header old.val).values T Datatype.Adapter.anchor Fin.elim0
def stringEq : Direct.Comparable (V (T := T) old) ((group old).field 0 (0 : Fin 3) (0 : Fin 1)) := by
  change DecidableEq (T.interpret Indreln.Source.Examples.stringCtor _ _).carrier
  rw [scalars Indreln.Source.Examples.stringCtor (by decide)]
  exact inferInstanceAs (DecidableEq (List UInt8))

def slots (i : Fin 1) (c : Fin 3) :
    ∀ j, Direct.Comparable (V (T := T) old) ((group old).field i c j) :=
  Fin.cases (fun _ => stringEq scalars old)
    (Fin.cases (Fin.cases (stringEq scalars old) (fun _ => ())) (fun _ _ => ())) c

@[instance_reducible] def termEq (h : (group old).Realizes T) : DecidableEq (Value T) :=
  cast (congrArg DecidableEq (h Datatype.Adapter.anchor Fin.elim0 0).symm)
    (Direct.compare (G := group old) (slots scalars old) (s := .member 0) ())

@[instance_reducible] def argsEq (h : (group old).Realizes T) (δ : TyEnv 0) :
    Indreln.Generation.EqualArgs T sig δ := by
  cases Subsingleton.elim δ Fin.elim0
  letI := termEq scalars old h
  exact fun _ x y => decidable_of_iff (∀ j, x j = y j) funext_iff.symm

end Silmaril.Logic.Lem.Recursion.Examples.Out10
