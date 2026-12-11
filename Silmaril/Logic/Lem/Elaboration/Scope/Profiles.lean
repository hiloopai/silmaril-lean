module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs
public import Silmaril.Logic.Lem.Datatype.Template.Defs
public import Silmaril.Logic.Lem.Numeric.Link.Family
public import Silmaril.Logic.Lem.Numeric.Thms
public import Silmaril.Logic.Lem.TupleShape.Thms

/-! # Shared declaration profiles below the file checker

The datatype and numeric source checkers re-export these same types.
Their parameter order and symbolic bodies survive module boundaries.
-/

@[expose] public section
namespace Silmaril.Logic.Lem

namespace Elaboration

/-- Components are separate even if an escaped identifier contains a dot. -/
abbrev Key := List String

abbrev Check := Except Surface.Diagnostic

def reject {α : Type _} (s : Surface.Span) (msg : String) : Check α :=
  .error ⟨s, msg⟩

end Elaboration

namespace Numeric
open Core (NumExpr)

/-- Compare symbolic sizes and recursively compare every finite argument. -/
def Ty.decEq {n k : Nat} (x y : Ty n k) : Decidable (x = y) := by
  cases x <;> cases y
  case param.param i j => exact decidable_of_iff (i = j) (by simp)
  case bool.bool => exact isTrue rfl
  case nat.nat => exact isTrue rfl
  case list.list a b =>
    letI := a.decEq b
    exact decidable_of_iff (a = b) (by simp)
  case arr.arr a b c d | prod.prod a b c d =>
    letI := a.decEq c
    letI := b.decEq d
    exact decidable_of_iff (a = c ∧ b = d) (by simp)
  case named.named c sizes args c' sizes' args' =>
    exact if h : c = c' then by
      subst c'
      letI (i : Fin c.arity) : Decidable (args i = args' i) := (args i).decEq (args' i)
      exact decidable_of_iff ((∀ i, sizes i = sizes' i) ∧ ∀ i, args i = args' i)
        (by simp only [Ty.named.injEq, heq_eq_eq, true_and, funext_iff])
    else isFalse (fun e => h (Ty.named.inj e).1)
  all_goals exact isFalse (by intro h; cases h)
termination_by structural x

instance {n k : Nat} : DecidableEq (Ty n k) := Ty.decEq

deriving instance DecidableEq for Scheme

namespace Source
open Elaboration (Check reject)

inductive LengthOf (ns : List String) : Surface.LengthNode → NumExpr ns.length → Prop
  | var (i : Fin ns.length) : LengthOf ns (.var (ns.get i)) (.var i)
  | lit (v) : LengthOf ns (.const v) (.lit v)
  | paren {x a} : LengthOf ns x.val a → LengthOf ns (.paren x) a
  | add {x y a b} : LengthOf ns x.val a → LengthOf ns y.val b → LengthOf ns (.plus x y) (.add a b)
  | mul {x y a b} : LengthOf ns x.val a → LengthOf ns y.val b → LengthOf ns (.times x y) (.mul a b)

def length (ns : List String) : (x : Surface.Length) → Check {a // LengthOf ns x.val a}
  | ⟨sp, .var x⟩ =>
    if h : ns.idxOf x < ns.length then
      let i := (⟨ns.idxOf x, h⟩ : Fin ns.length)
      have e : ns.get i = x := List.getElem_idxOf h
      .ok ⟨.var i, e ▸ LengthOf.var i⟩
    else reject sp s!"unbound length variable ''{x}"
  | ⟨_, .const v⟩ => .ok ⟨.lit v, .lit v⟩
  | ⟨_, .paren x⟩ => do
    let ⟨a, ha⟩ ← length ns x
    return ⟨a, .paren ha⟩
  | ⟨_, .plus x y⟩ => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    return ⟨.add a b, .add ha hb⟩
  | ⟨_, .times x y⟩ => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    return ⟨.mul a b, .mul ha hb⟩
-- A natural measure lets the kernel reduce length checks on parsed literals.
termination_by x => sizeOf x

structure Params where
  types : List String
  sizes : List String
  deriving DecidableEq

structure Signature where
  params : Params
  scheme : Scheme params.types.length params.sizes.length
  deriving DecidableEq

end Source

/-- Both arities and all constraints are part of scheme identity. -/
structure FamilyProfile where
  arity : Nat
  lengths : Nat
  scheme : Scheme arity lengths
  deriving DecidableEq

def Source.Signature.profile (sig : Source.Signature) : FamilyProfile :=
  ⟨_, _, sig.scheme⟩

def Family.profile {F : Core.Fragment} (f : Family F) : FamilyProfile :=
  ⟨_, _, f.scheme⟩

end Numeric

namespace Datatype.Source
open Core
open Elaboration (Key)

inductive Kind where
  | ty | length
  deriving DecidableEq, Repr

structure Profile where
  order : List Kind
  types : List String
  lengths : List String
  deriving DecidableEq

def profile : List Surface.Param → Profile
  | [] => ⟨[], [], []⟩
  | .ty x :: ps =>
    let p := profile ps
    ⟨.ty :: p.order, x.val :: p.types, p.lengths⟩
  | .length x :: ps =>
    let p := profile ps
    ⟨.length :: p.order, p.types, x.val :: p.lengths⟩

abbrev Profile.Ty (p : Profile) := Template p.types.length p.lengths.length
abbrev Profile.Num (p : Profile) := NumExpr p.lengths.length

/-- Only an abbreviation with non-unique tuple grouping needs a saved
key. It travels with the ordinary body through every lexical table. -/
structure Entry where
  params : Profile
  body : params.Ty
  key? : Option (TupleShape.Symbolic.Key body) := none
  deriving DecidableEq

/-- A missing key can be reconstructed only for a uniquely grouped
template. The anchor checks the type structure before substitution. -/
def Entry.HasKey (e : Entry) (k : TupleShape.Symbolic.Key e.body) : Prop :=
  e.key? = some k ∨ e.key? = none ∧ TupleShape.clear (e.body.erase Adapter.anchor) ∧ k.val = e.body

theorem Entry.HasKey.unique {e : Entry} {x y : TupleShape.Symbolic.Key e.body}
    (h : e.HasKey x) (g : e.HasKey y) : x = y := by
  rcases h with h | ⟨h, _, hx⟩ <;> rcases g with g | ⟨g, _, hy⟩ <;> grind

def Entry.grouping (e : Entry) : Option {k // e.HasKey k} :=
  match h : e.key? with
  | some k => some ⟨k, .inl h⟩
  | none =>
    if clear : TupleShape.clear (e.body.erase Adapter.anchor) then
      let k := TupleShape.Symbolic.ofClear e.body clear
      some ⟨k, .inr ⟨h, clear, rfl⟩⟩
    else none

def Profile.head (p : Profile) (path : Key) (name : String) : TypeCtor :=
  ⟨path, name, p.types.length, p.lengths.length⟩

def Profile.nominal (p : Profile) (path : Key) (name : String) : Entry :=
  ⟨p, .named (p.head path name) NumExpr.var Numeric.Ty.param, none⟩

inductive Arg (p : Profile) where
  | ty (t : p.Ty)
  | length (a : p.Num)

namespace Arg
variable {p : Profile}

def kind : Arg p → Kind
  | .ty _ => .ty
  | .length _ => .length

def types (xs : List (Arg p)) : List p.Ty :=
  xs.filterMap fun a => match a with | .ty t => some t | _ => none

def lengths (xs : List (Arg p)) : List p.Num :=
  xs.filterMap fun a => match a with | .length n => some n | _ => none

structure Fits (xs : List (Arg p)) (q : Profile) : Prop where
  order : xs.map kind = q.order
  types : (types xs).length = q.types.length
  lengths : (lengths xs).length = q.lengths.length

instance (xs : List (Arg p)) (q : Profile) : Decidable (Arg.Fits xs q) :=
  decidable_of_iff
    (xs.map Arg.kind = q.order ∧ (Arg.types xs).length = q.types.length ∧
      (Arg.lengths xs).length = q.lengths.length)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun h => ⟨h.order,h.types,h.lengths⟩⟩

def expand (e : Entry) (xs : List (Arg p)) (ok : Fits xs e.params) : p.Ty :=
  e.body.subst (fun i => Template.arguments (types xs) (i.cast ok.types.symm))
    (fun i => Template.lengthArgs (lengths xs) (i.cast ok.lengths.symm))

theorem expand_erase (e : Entry) (xs : List (Arg p)) (ok : Fits xs e.params)
    (ν : Sizes p.lengths.length) :
    (expand e xs ok).erase ν =
      (e.body.erase (fun i => ((lengths xs).get (i.cast ok.lengths.symm)).eval ν)).subst
        (fun i => ((types xs).get (i.cast ok.types.symm)).erase ν) :=
  by rw [expand, Template.arguments_eq, Template.lengthArgs_eq, Numeric.Ty.erase_subst]

/-- Instantiate a frozen template with source keys at precisely the
ordinary argument slots. Numeric arguments keep their original order. -/
def expandKey (e : Entry) (xs : List (Arg p)) (ok : Fits xs e.params)
    (k : TupleShape.Symbolic.Key e.body)
    (ts : ∀ i : Fin e.params.types.length,
      TupleShape.Symbolic.Key (Template.arguments (types xs) (i.cast ok.types.symm))) :
    TupleShape.Symbolic.Key (expand e xs ok) :=
  k.subst ts (fun i => Template.lengthArgs (lengths xs) (i.cast ok.lengths.symm))

theorem expandKey_erase (e : Entry) (xs : List (Arg p)) (ok : Fits xs e.params)
    (k : TupleShape.Symbolic.Key e.body) (ts) (ν : Sizes p.lengths.length) :
    (expandKey e xs ok k ts).val.erase ν =
      (k.val.erase (fun i => ((lengths xs).get (i.cast ok.lengths.symm)).eval ν)).subst
        (fun i => (ts i).val.erase ν) := by
  simp only [expandKey, TupleShape.Symbolic.Key.subst, Numeric.Ty.erase_subst, Template.lengthArgs_eq]

theorem expandKey_lower (e : Entry) (xs : List (Arg p)) (ok : Fits xs e.params)
    (k : TupleShape.Symbolic.Key e.body) (ts) (ν : Sizes p.lengths.length) :
    TupleShape.lower ((expandKey e xs ok k ts).val.erase ν) = (expand e xs ok).erase ν :=
  ((expandKey e xs ok k ts).erase ν).property.2

end Arg

end Datatype.Source
end Silmaril.Logic.Lem
