module

public import Silmaril.Logic.Lem.Sugar.Operators.Defs

/-! # A nominal set type at the source boundary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Sets
open Core Pattern

abbrev head : TypeCtor := ⟨[], "set", 1, 0⟩

variable {n d : Nat} {Γ : Ctx n d} {a : Ty n}

def ty (a : Ty n) : Ty n := .named head Fin.elim0 (fun _ => a)

def meaning : head.Meaning := fun _ args => arrCarrier (args 0) ⟨Bool, false⟩

def Realizes (T : TypeModel) := T.interpret head = meaning

theorem realizes_bind (T : TypeModel) : Realizes (T.bind head meaning) :=
  TypeModel.bind_self ..

inductive Sym : Scheme → Type where
  | box : Sym ⟨1, .arr (setTy (.param 0)) (ty (.param 0))⟩
  | unbox : Sym ⟨1, .arr (ty (.param 0)) (setTy (.param 0))⟩
  | natEq : Sym ⟨0, .arr .nat (setTy .nat)⟩

def fragment : Fragment := ⟨Sym⟩

variable {T : TypeModel} {F : Fragment} {M : Model F}

theorem carrier (h : Realizes T) (δ : TyEnv n) (a : Ty n) :
    Val δ (ty a) = Val δ (setTy a) :=
  congrArg (fun f : head.Meaning => (f Fin.elim0 (fun _ => a.denote δ)).carrier) h

def model (h : Realizes T) : Model fragment
  | _, .box, δ => cast (carrier h δ (.param 0)).symm
  | _, .unbox, δ => cast (carrier h δ (.param 0))
  | _, .natEq, _ => fun (x y : Nat) => decide (x = y)

structure Codec (M : Model F) where
  realizes : Realizes T
  included : Includes M (model realizes)

/-- A binary test on computed values, independent of numeral elaboration. -/
def Codec.naturals (k : Codec M) : EqualityAt M (.nat : Ty n) :=
  .test (fun t => .app (.global ⟨_, k.included.hom _ Sym.natEq, Fin.elim0⟩) t) fun {_} {Γ} δ ρ t x =>
    let eq : Term fragment Γ (.arr .nat (setTy .nat)) := .global ⟨_, Sym.natEq, Fin.elim0⟩
    (congrArg (fun N => eq.eval N δ ρ (t.eval M δ ρ) x = true) k.included.agrees).to_iff.trans
      (@decide_eq_true_iff _ (Nat.decEq (t.eval M δ ρ) x))

def Codec.write (k : Codec M) : Term F Γ (.arr (setTy a) (ty a)) :=
  .global ⟨_, k.included.hom _ Sym.box, fun _ => a⟩

def Codec.read (k : Codec M) : Term F Γ (.arr (ty a) (setTy a)) :=
  .global ⟨_, k.included.hom _ Sym.unbox, fun _ => a⟩

def Codec.members (k : Codec M) (δ : TyEnv n) (a : Ty n) (v : Val δ (ty a)) : Val δ (setTy a) :=
  cast (carrier k.realizes δ a) v

/-- Use the predicate representation internally and the nominal type at
a source boundary that distinguishes sets from Boolean functions. -/
inductive Representation (M : Model F) where
  | predicate
  | nominal (codec : Codec M)

def Representation.type : Representation M → Ty n → Ty n
  | .predicate => setTy
  | .nominal _ => ty

def Representation.element? (r : Representation M) (t : Ty n) : Option (Ty n) := do
  let a ← match t with
    | .arr a .bool => some a
    | .named c _ args => if h : 0 < c.arity then some (args ⟨0, h⟩) else none
    | _ => none
  guard (r.type a = t)
  return a

def Representation.unpack : (r : Representation M) → Term F Γ (r.type a) → Term F Γ (setTy a)
  | .predicate, t => t
  | .nominal k, t => .app k.read t

end Silmaril.Logic.Lem.Sugar.Sets
