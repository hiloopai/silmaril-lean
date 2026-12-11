module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Output.Check

/-! # Reading elaborated HOL4 and Isabelle/HOL expressions

The input is a sequence of fields from a native kernel term. The reader
builds existing Core syntax. It has no access to the expected Lem body.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core
open Elaboration (Key Job World Build)
open Directives.Linker

variable {F : Fragment} {a : Ty 0} {d : Nat}

abbrev Fields := List String

/-- One entry per ground instance, even if it occurs more than once.
A HOL4 name is a theory and a constant. For Isabelle the first field
is the theory and the second is the remaining qualified name. -/
structure ImportsTable (F : Fragment) where
  name : Ref F 0 → Key
  instances : List (Ref F 0)

def ImportsTable.find (I : ImportsTable F) (k : Key) (A : Ty 0) : Option (Ref F 0) :=
  match I.instances.filter (fun r => decide (I.name r = k ∧ r.type = A)) with
  | [r] => some r
  | _ => none

/-- Use the linker's constructor anchor, also for bound variables. The
argument map on the nullary head is empty. Keeping the same spelling
allows the kernel to reduce nominal type checks under binders. -/
abbrev orderingType : Ty 0 :=
  .named ⟨["Basic_classes"], "ordering", 0, 0⟩ Datatype.Adapter.anchor (fun _ => .bool)

abbrev sumType (a b : Ty 0) : Ty 0 :=
  .named Library.Structural.Either.head Datatype.Adapter.anchor (args₂ a b)

theorem sumType_eq (a b : Ty 0) : sumType a b = Library.Structural.Either.ty a b := by
  unfold sumType Library.Structural.Either.ty
  congr 1

abbrev optionType (a : Ty 0) : Ty 0 :=
  .named Library.Structural.Maybe.head Datatype.Adapter.anchor (fun _ => a)

theorem orderingType_eq : orderingType = Library.Collections.ordering := by
  unfold orderingType Library.Collections.ordering
  congr 1; exact Subsingleton.elim _ _

theorem optionType_eq (a : Ty 0) : optionType a = Library.Structural.Maybe.ty a := rfl

/-- The native readers match the qualified type operators before exporting
these tags. Type variables and other operators are outside this profile. -/
def readType : Nat → Fields → Option (Ty 0 × Fields)
  | _ + 1, "bool" :: xs => some (.bool, xs)
  | _ + 1, "nat" :: xs => some (.nat, xs)
  | _ + 1, "int" :: xs => some (Library.Scalar.integer, xs)
  | _ + 1, "word32" :: xs => some (Library.Numbers.FixedTypes.int32, xs)
  | _ + 1, "word64" :: xs => some (Library.Numbers.FixedTypes.int64, xs)
  | _ + 1, "rat" :: xs => some (Library.Numbers.Rational.ty, xs)
  | _ + 1, "real" :: xs => some (Library.Scalar.atom ["Num"] "real", xs)
  | _ + 1, "char" :: xs => some (Library.Scalar.char, xs)
  | _ + 1, "num" :: xs => some (Library.Scalar.numeral, xs)
  | _ + 1, "ordering" :: xs => some (orderingType, xs)
  | n + 1, "sum" :: xs => do
      let (A, xs) ← readType n xs
      let (B, xs) ← readType n xs
      return (sumType A B, xs)
  | n + 1, "option" :: xs => do
      let (A, xs) ← readType n xs
      return (optionType A, xs)
  | n + 1, "list" :: xs => do
      let (A, xs) ← readType n xs
      return (.list A, xs)
  | n + 1, op :: xs => do
      guard (op == "arr" || op == "prod")
      let (A, xs) ← readType n xs
      let (B, xs) ← readType n xs
      return (if op == "arr" then .arr A B else .prod A B, xs)
  | _, _ => none

def readBody (I : ImportsTable F) (fuel d : Nat) (xs : Fields) : Option (Core.Linked F 0 d × Fields) :=
  match fuel, xs with
  | _ + 1, "true" :: xs => some (.bool true, xs)
  | _ + 1, "false" :: xs => some (.bool false, xs)
  | _ + 1, "bound" :: k :: xs => do
      let i ← (List.finRange d).find? (fun j => decide (toString j.val = k))
      return (.var i, xs)
  | n + 1, "const" :: thy :: name :: xs => do
      let (A, xs) ← readType n xs
      let r ← I.find [thy, name] A
      return (.global r, xs)
  | n + 1, "abs" :: xs => do
      let (A, xs) ← readType n xs
      let (b, xs) ← readBody I n (d + 1) xs
      return (.lam A b, xs)
  | n + 1, "app" :: xs => do
      let (f, xs) ← readBody I n d xs
      let (x, xs) ← readBody I n d xs
      return (.app f x, xs)
  | _, _ => none

/-- Read a closed, typed RHS or proposition. The first four fields
identify the profile, kind, theory and constant or assertion. -/
def read (I : ImportsTable F) (header : Fields) (A : Ty 0) (xs : Fields) :
    Option (Term F Fin.elim0 A) := do
  guard (xs.take 4 == header)
  let (B, xs) ← readType xs.length (xs.drop 4)
  guard (A == B)
  let (e, []) ← readBody I xs.length 0 xs | none
  e.check Fin.elim0 A

/-- Canonical readback with explicit parameter indices. The ground decoder still rejects parameters. -/
def typeFieldsAt {n : Nat} : Ty n → Fields
  | .bool => ["bool"]
  | .nat => ["nat"]
  | .list A => "list" :: typeFieldsAt A
  | .arr A B => "arr" :: typeFieldsAt A ++ typeFieldsAt B
  | .prod A B => "prod" :: typeFieldsAt A ++ typeFieldsAt B
  | .named ⟨["Num"], "integer", 0, 0⟩ .. => ["int"]
  | .named ⟨["Num"], "int32", 0, 0⟩ .. => ["word32"]
  | .named ⟨["Num"], "int64", 0, 0⟩ .. => ["word64"]
  | .named ⟨["Num"], "rational", 0, 0⟩ .. => ["rat"]
  | .named ⟨["Num"], "real", 0, 0⟩ .. => ["real"]
  | .named ⟨[], "char", 0, 0⟩ .. => ["char"]
  | .named ⟨[], "numeral", 0, 0⟩ .. => ["num"]
  | .named ⟨["Basic_classes"], "ordering", 0, 0⟩ .. => ["ordering"]
  | .named ⟨["Either"], "either", 2, 0⟩ _ args => "sum" :: typeFieldsAt (args 0) ++ typeFieldsAt (args 1)
  | .named ⟨["Maybe"], "maybe", 1, 0⟩ _ args => "option" :: typeFieldsAt (args 0)
  | .param i => ["param", toString i.val]
  | .named .. => ["unsupported"]

abbrev typeFields : Ty 0 → Fields := typeFieldsAt

def bodyFieldsAt {n : Nat} (name : Ref F n → Key) : {d : Nat} → Core.Linked F n d → Fields
  | _, .bool b => [if b then "true" else "false"]
  | _, .var i => ["bound", toString i.val]
  | _, .global r => "const" :: name r ++ typeFieldsAt r.type
  | _, .lam A b => "abs" :: typeFieldsAt A ++ bodyFieldsAt name b
  | _, .app f x => "app" :: bodyFieldsAt name f ++ bodyFieldsAt name x

abbrev bodyFields (I : ImportsTable F) {d : Nat} (x : Core.Linked F 0 d) := bodyFieldsAt I.name x

/-- Partial structural equality. Two missing identities never match. -/
def agrees {w : World} (ids : w.Identities) :
    {d : Nat} → Core.Linked w.frag 0 d → Core.Linked w.frag 0 d → Bool
  | _, .var i, .var j => decide (i = j)
  | _, .bool b, .bool c => decide (b = c)
  | d, .global r, .global s =>
      match ids _ s.sym with
      | none => false
      | some k => decide (instance? ids (d := d) (.global r) = some (k.val, List.ofFn s.args))
  | _, .lam A x, .lam B y => decide (A = B) && agrees ids x y
  | _, .app f x, .app g y => agrees ids f g && agrees ids x y
  | _, _, _ => false

variable {t : Surface.Target} {reg w fs} {b : Build t reg w fs}

def definitionKey : Job → Option Key
  | .definition k .. => some k
  | _ => none

/-- Access to a named result of this build. Require an ordinary
definition job when checking a definition rather than an import. -/
inductive Subject (b : Build t reg w fs) : Ty 0 → Type 1 where
  | definition {path A} (v : Shallow.Value b path ⟨0, A⟩)
      (job : v.key ∈ b.files.jobs.filterMap definitionKey) : Subject b A
  | specialize {path scheme} (v : Shallow.Value b path scheme)
      (job : v.key ∈ b.files.jobs.filterMap definitionKey) (args : Fin scheme.arity → Ty 0) :
      Subject b (scheme.body.subst args)
  | claim {k} (q : Shallow.NamedClaim b k) : Subject b .bool

/-- Never use the definition being checked as its own primitive. -/
def Subject.allows (retain : Selection) : Subject b a → Bool
  | .definition v _ => !(retain v.key)
  | .specialize v _ _ => !(retain v.key)
  | .claim _ => true

def Subject.term : Subject b a → Term b.world.frag Fin.elim0 a
  | .definition v _ => Indreln.Binders.global v.symbol
  | .specialize v _ args => .global ⟨_, v.symbol, args⟩
  | .claim q => q.claim.term

/-- The flat, non-ASCII output profile. Reject nested paths or a
different name chosen during backend allocation. -/
def Subject.header (s : Subject b a) : Option Fields := do
  let profile ← match t with
    | .hol => some "hol"
    | .isabelle => some "isabelle"
    | _ => none
  let h ← (Output.ofBuild b).toOption
  let defHeader := fun k => do
    let id ← Output.identifier h.val t ⟨.function, k⟩ false
    let [m, name] := id.path | none
    return [profile, "def", m, name]
  match a, s with
  | _, .definition v _ => defHeader v.key
  | _, .specialize v _ _ => defHeader v.key
  | .bool, .claim (k := k) _ =>
      let [m, label] := k | none
      return [profile, "claim", Output.modulePart h.val t [] m ++ "Auxiliary", label]

def Subject.decode (s : Subject b a) (I : ImportsTable F) (xs : Fields) :=
  s.header.bind fun header => read I header a xs

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
