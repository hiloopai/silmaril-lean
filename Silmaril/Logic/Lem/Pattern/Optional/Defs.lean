module

public import Silmaril.Logic.Lem.Core.Datatype
public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

/-! # Case operators for a generated polymorphic optional type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern

open Core

/-- A profile for the two ordered constructors of an optional value. -/
structure Optional where
  modulePath : List String
  name : String
  emptyName : String
  someName : String

namespace Optional

variable (o : Optional)

abbrev decl : Datatype.Decl :=
  ⟨o.modulePath, o.name, 1, [⟨o.emptyName, [], 0⟩, ⟨o.someName, [0], 0⟩]⟩

variable {n d : Nat} {Γ : Ctx n d}

abbrev ty (a : Ty n) := o.decl.self (fun _ => a)

def absent (a : Ty n) : Term o.decl.fragment Γ (o.ty a) :=
  o.decl.ctorTerm (fun _ => a) (0 : Fin 2)

def present (a : Ty n) : Term o.decl.fragment Γ (.arr a (o.ty a)) :=
  o.decl.ctorTerm (fun _ => a) (1 : Fin 2)

def casesOp (a b : Ty n) :
    Term o.decl.fragment Γ (.arr b (.arr (.arr a b) (.arr (o.ty a) b))) :=
  o.decl.caseTerm (fun _ => a) b

variable {I : TypeModel} (h : o.decl.Realizes I) (δ : TyEnv n) (a : Ty n)

def emptyValue : Val δ (o.ty a) := (o.absent a).value h.model δ

def wrap : Val δ a → Val δ (o.ty a) := (o.present a).value h.model δ

def bits {δ' : TyEnv 1} (read : (δ' 0).carrier → Bits) (t : o.decl.Tree δ') : Bits :=
  o.decl.cases (Fin.cases (fun _ _ => Bits.zero)
    (Fin.cases (fun p _ => Bits.node true (read (p (0 : Fin 1))) Bits.zero) (fun i => i.elim0))) t

def read (sizes : Fin 0 → Nat) (δ' : TyEnv 1)
    (code : (i : Fin 1) → (δ' i).carrier → Bits)
    (x : (I.interpret o.decl.head sizes δ').carrier) : Bits :=
  have eq : sizes = Fin.elim0 := funext fun i => i.elim0
  o.bits (code 0) (h.unpack (eq ▸ x))

/-- Extend only the observations at this head. No change to the symbol or type models. -/
@[instance_reducible] def observations (base : @Observations I) : @Observations I where
  named c := if e : o.decl.head = c then e ▸ o.read h else base.named c

def Tracks {obs : @Observations I} : Prop :=
  @Observations.named I obs o.decl.head = o.read h

variable {F : Fragment} {M : @Model I F} (A : Includes M h.model)

/-- Constant Boolean handlers give complementary tests for the two cases. -/
def test (someTag : Bool) : Op F (o.ty a) .bool := fun u =>
  .app (.app (.app ((o.casesOp a .bool).map A.hom) (.bool (!someTag))) (.lam (.bool someTag))) u

/-- A term of the payload type is needed only to give the selector a total value on failure. -/
abbrev Default (F : Fragment) (a : Ty n) := ∀ {d} {Γ : Ctx n d}, Term F Γ a

def select (otherwise : Default F a) : Op F (o.ty a) a := fun u =>
  .app (.app (.app ((o.casesOp a a).map A.hom) otherwise) (.lam (.var 0))) u

end Optional

end Silmaril.Logic.Lem.Pattern
