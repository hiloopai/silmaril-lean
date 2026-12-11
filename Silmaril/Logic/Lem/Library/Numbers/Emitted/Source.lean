module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Thms

/-! # Observe the two actual operands of a source equality

The dictionary resolution is checked separately from both operand values.
No universal quantifier has to run on an infinite carrier.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted

open Core Standard.VerifiedTargets
open Directives.Linker (beta compareBodiesWith)
open HOL4.FromLem.Basic.Lowering.Comparator (candidate method scheme)

abbrev Closed (F : Fragment) (a : Ty 0) := Term F Fin.elim0 a

variable {F : Fragment} {r : Ty 0} {m : Nat} {Γ : Ctx 0 m}

structure Operands (a : Ty 0) (t : Term F Γ r) where
  op : Term F Γ (a.arr (a.arr r))
  lhs : Term F Γ a
  rhs : Term F Γ a
  form : t = .app (.app op lhs) rhs

def operands? (a : Ty 0) : (t : Term F Γ r) → Option (Operands a t)
  | .app (a := b) (.app (a := c) f x) y =>
    if h : b = a ∧ c = a then
      let f' := cast (congrArg₂ (fun c b => Term F Γ (Ty.arr c (.arr b r))) h.2 h.1) f
      let x' := cast (congrArg (Term F Γ) h.2) x
      let y' := cast (congrArg (Term F Γ) h.1) y
      some ⟨f', x', y', by rcases h with ⟨rfl,rfl⟩; rfl⟩
    else none
  | _ => none

namespace Source

variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)
  {k : Elaboration.Key} {w : Elaboration.World}

abbrev D := Rational.types d.prepared.types
theorem types : d.development.world.types = D d :=
  d.development.files.extension.types_eq.trans d.prepared.rationals.eq_types.symm
abbrev eval {a : Ty 0} (u : Closed d.development.world.frag a) : @Val _ (D d) Fin.elim0 a :=
  @Term.value _ (D d) _ _ (d.development.world.runtimeAt (types d)) u Fin.elim0

/-- The runtime reading is independent of the carrier equality
used to put each result in a concrete type. -/
theorem value_heq {A B : TypeModel} {a : Ty 0}
    (e : w.types = A) (f : w.types = B) (u : Closed w.frag a) :
    HEq (@Term.value _ A _ _ (w.runtimeAt e) u Fin.elim0)
      (@Term.value _ B _ _ (w.runtimeAt f) u Fin.elim0) := by cases e; cases f; rfl

abbrev Structural (w : Elaboration.World) :=
  {c : w.frag.Const Basic.Op.structural.scheme //
    Basic.Op.structural.Realized w.frame ∧ w.lookup Basic.Op.structural.key = some ⟨_, c⟩}

/-- Unfold both sides so an earlier inline replacement of the
equality instance can be compared with the installed expression. -/
def matchEq? (e : Structural d.development.world) (a : Ty 0)
    (op : Closed d.development.world.frag (a.arr (a.arr .bool))) :
    Option (PLift (∀ (T : TypeModel) (M : @Model T d.development.world.frag),
      (unfoldTerm d.development.files.extension primitivesOnly op).value M =
        (unfoldTerm d.development.files.extension primitivesOnly (candidate a _ e.val false true)).value M)) :=
  compareBodiesWith (s := scheme a) d.development.world.symbolEq
    (unfoldTerm d.development.files.extension primitivesOnly op)
    (unfoldTerm d.development.files.extension primitivesOnly (candidate a _ e.val false true))

structure EqualAt (u : Closed d.development.world.frag .bool) (a : Ty 0) where
  args : Operands a u
  equality : Structural d.development.world
  matched : (matchEq? d equality a args.op).isSome

def equalAt? (u : Closed d.development.world.frag .bool) (a : Ty 0) : Option (EqualAt d u a) := do
  let args ← operands? a u
  let e ← ToIsabelle.Basic.structural? d
  if h : (matchEq? d e a args.op).isSome then return ⟨args, e, h⟩ else none

abbrev Equality (q : Shallow.NamedClaim d.development k) (a : Ty 0) := EqualAt d (beta q.claim.term) a

def equality? (q : Shallow.NamedClaim d.development k) (a : Ty 0) : Option (Equality d q a) :=
  equalAt? d (beta q.claim.term) a

end Source
end Silmaril.Logic.Lem.Library.Numbers.Emitted
