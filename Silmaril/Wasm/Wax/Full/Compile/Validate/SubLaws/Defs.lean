module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Defs

@[expose] public section

/-! # Well-formed type environments

`TypeEnv.Wf` lists the properties of a module's type environment that make its subtyping
a preorder (`SubLaws.Thms`: `valSub_trans`, and `Decl.Module`'s `SubLaws` for module
contexts). Every module accepted by `checkTypes` is meant to satisfy them. That claim is
not proved here. `checkWf` decides `Wf` (`checkWf_iff`), so the claim can be checked
module by module:

* `canonSize`: every type has a canonical class.
* `superLt`: a declared supertype comes earlier (checked by `checkTypes`).
* `superKind`: a supertype has the same composite kind (`func`, `struct`, `array`,
  `cont`), as `checkTypes`' supertype matching requires.
* `coherent`: equivalent types have the same kind and equivalent supertypes. This holds
  for `canonTable` by construction, because the canonical key contains the kind and the
  canonical class of the supertype.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The composite kind of a composite type. -/
def compKind : BCompType → Nat
  | .func _ => 0 | .struct _ => 1 | .array _ => 2 | .cont _ => 3

namespace TypeEnv
variable (E : TypeEnv)

/-- The reflexive closure of `valSub`: the subtyping of a module context. -/
def closure (u t : BValType) : Bool := u == t || E.valSub u t

def kindOf (x : Nat) : Option Nat := E.types[x]?.map (compKind ·.typ)

def sup? (x : Nat) : Option Nat := E.types[x]? >>= (·.supertype)

/-- Following declared supertypes: `Up E x z` when `z` is reached from `x` by zero or
more declared-supertype edges (`E.sup? x = some s`). -/
inductive Up (E : TypeEnv) : Nat → Nat → Prop
  | refl (x : Nat) : Up E x x
  | step {x s z : Nat} (h : E.sup? x = some s) (r : Up E s z) : Up E x z

/-- Equivalence of two optional supertypes. -/
def supEqv : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => E.eqv a b
  | _, _ => false

structure Wf : Prop where
  canonSize : E.canon.size = E.types.size
  superLt : ∀ x s, E.sup? x = some s → s < x
  superKind : ∀ x s, E.sup? x = some s → E.kindOf s = E.kindOf x
  coherent : ∀ x y, E.eqv x y = true → E.kindOf x = E.kindOf y ∧ E.supEqv (E.sup? x) (E.sup? y) = true

def checkWf : Bool :=
  E.canon.size == E.types.size &&
  (List.range E.types.size).all (fun x =>
    match E.sup? x with
    | some s => decide (s < x) && E.kindOf s == E.kindOf x
    | none => true) &&
  (List.range E.types.size).all (fun x => (List.range E.types.size).all fun y =>
    !E.eqv x y || (E.kindOf x == E.kindOf y && E.supEqv (E.sup? x) (E.sup? y)))

end TypeEnv

end Silmaril.Wasm.Wax.Full.Validate
