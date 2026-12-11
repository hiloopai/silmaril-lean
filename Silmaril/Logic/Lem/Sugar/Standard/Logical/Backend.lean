module

public import Silmaril.Logic.Lem.Sugar.Standard.Logical.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Init.Data.List.Sort.Basic

/-! # Collection expressions from the pinned Lem tests

The cons chain and two nested ranges are from tests/backends/exps.lem at 3802cb04b53d
(NOTICES/Lem/LICENSE). The local prelude selects the standard natural
numeral conversion and comparison. The other files select the record
projection and six polymorphic definitions from tests/ident_backend/basic_exprs.lem
and the two list universals from tests/backends/pats3.lem.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
open scoped Silmaril.Logic.Lem.Shallow
open Core

def query := lem_files% [
"num.lem" =>
"class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natLess : nat -> nat -> bool",
"exps.lem" =>
"open import Num
let (<) (a:nat) (b:nat) = natLess a b
let test30 = { ((m: set nat),n) | forall (m IN {{1;2}; {3;4}; {5;6}}) (n IN m) | n < 5 }
let test38 = forall ((m:set nat) IN {{1;2}; {3;4}; {5;6}}) (n IN m). n < (5:nat)"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

include ok in
theorem checked : (Lem.Standard.linkFiles t query.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standardWith t (some q) (checked t ok q)

theorem linked_ok : Lem.Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  query.standardWith_ok (checked t ok q)

def universal := (Shallow.value? (linked t ok q).development ["Exps", "test38"] ⟨0, .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def declared := (((linked t ok q).development.world.lookup ["Exps", "test30"]).get
  (by rcases ok with rfl | rfl <;> lem_rfl)).1

theorem imageType : declared t ok q = ⟨0, Sets.ty Rows.pairTy⟩ := by
  rcases ok with rfl | rfl <;> lem_rfl

def image := (Shallow.value? (linked t ok q).development ["Exps", "test30"] ⟨0, Sets.ty Rows.pairTy⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

/-- Membership at an arbitrary pair of a characteristic predicate and a natural. -/
def contains (m : Nat → Bool) (n : Nat) : Bool :=
  let _ := (linked t ok q).prepared.types
  let k := (linked t ok q).prepared.sets
  let s := cast (Sets.carrier k Fin.elim0 Rows.pairTy) ((image t ok q).apply Fin.elim0)
  s (cast (Sets.carrier k Fin.elim0 .nat).symm m, n)

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend

namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Projection
open scoped Silmaril.Logic.Lem.Shallow

def query := lem_files% [
  "basic_classes.lem" =>
    "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
     declare hol target_rep function unsafe_structural_equality = infix `=`
     declare isabelle target_rep function unsafe_structural_equality = infix `=`
     let inline {hol;isabelle} (=) = unsafe_structural_equality",
  "num.lem" =>
    "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
     val natFromNumeral : numeral -> nat
     instance (Numeral nat) let fromNumeral n = natFromNumeral n end",
  "basic_exprs.lem" => "open import Basic_classes Num
type t2= <| fn1 : nat|>
let test66 = { r.fn1 | r = <| fn1 = 2 |> }"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
  (q : (D : Core.TypeModel) → Lem.Standard.Predicates D)
include ok in
theorem checked : (Lem.Standard.linkFiles t query.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standardWith t (some q) (checked t ok q)

theorem linked_ok : Lem.Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  query.standardWith_ok (checked t ok q)

/-- The implicit record binder does not become an exported parameter. -/
theorem exported :
    ((linked t ok q).development.world.lookup ["Basic_exprs","test66"]).map (·.1) = some ⟨0, Sets.ty .nat⟩ := by
  rcases ok with rfl | rfl <;> lem_rfl

def image := (Shallow.value? (linked t ok q).development ["Basic_exprs", "test66"] ⟨0, Sets.ty .nat⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def contains (n : Nat) : Bool :=
  let k := (linked t ok q).prepared.sets
  cast (Sets.carrier k Fin.elim0 .nat) ((image t ok q).apply Fin.elim0) n

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Projection

namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Basic
open scoped Silmaril.Logic.Lem.Shallow
open Core

inductive Example where
  | test48 | test49 | test50 | test51 | test53 | test62

/-- Check each original unsigned definition in isolation. This bounds the
cost of kernel conversion and rules out reliance on earlier definitions. -/
def query : Example → Σ ss, Shallow.Parsed ss
  | .test48 => ⟨_, lem_files% ["basic_exprs.lem" =>
    "let test48 = { x | true }"]⟩
  | .test49 => ⟨_, lem_files% ["basic_exprs.lem" =>
    "let test49 = { x | forall x | true }"]⟩
  | .test50 => ⟨_, lem_files% ["basic_exprs.lem" =>
    "let test50 = { ( x,y ) | forall x y | true }"]⟩
  | .test51 => ⟨_, lem_files% ["basic_exprs.lem" =>
    "let test51 s1 s2 = { ( x,y ) | forall ( x IN s1 ) ( y MEM s2 ) | true }"]⟩
  | .test53 => ⟨_, lem_files% ["basic_exprs.lem" =>
    "let test53 = { }"]⟩
  | .test62 => ⟨_, lem_files% ["basic_exprs.lem" =>
    "let test62 s1 s2 = [ y | forall ( ( x,y ) MEM s2 ) | true ]"]⟩

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

include ok in
theorem checked (e : Example) : (Lem.Standard.linkFiles t (query e).2.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> cases e <;> lem_rfl

def linked (e : Example) := (query e).2.standardWith t (some q) (checked t ok q e)

theorem linked_ok (e : Example) : Lem.Standard.linkSources t (query e).1 (some q) = .ok (linked t ok q e) :=
  (query e).2.standardWith_ok (checked t ok q e)

def secondsType : Scheme :=
  ⟨3, .arr (.param 0) (.arr (.list (.prod (.param 1) (.param 2))) (.list (.param 2)))⟩
def unary : Scheme := ⟨1, Sets.ty (.param 0)⟩
def pairTy : Ty 2 := .prod (.param 0) (.param 1)
def pairs : Scheme := ⟨2, Sets.ty pairTy⟩
def cross : Scheme := ⟨2, .arr (Sets.ty (.param 0)) (.arr (.list (.param 1)) (Sets.ty pairTy))⟩

def test48 := (Shallow.value? (linked t ok q .test48).development ["Basic_exprs", "test48"] unary).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def test49 := (Shallow.value? (linked t ok q .test49).development ["Basic_exprs", "test49"] unary).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def test50 := (Shallow.value? (linked t ok q .test50).development ["Basic_exprs", "test50"] pairs).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def test51 := (Shallow.value? (linked t ok q .test51).development ["Basic_exprs", "test51"] cross).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def test53 := (Shallow.value? (linked t ok q .test53).development ["Basic_exprs", "test53"] unary).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def test62 := (Shallow.value? (linked t ok q .test62).development ["Basic_exprs", "test62"] secondsType).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

/-- The three parameters of test62 include its unused first argument. -/
def seconds (X A B : HOL.Pointed) : X.carrier → List (A.carrier × B.carrier) → List B.carrier :=
  (test62 t ok q).apply (fun i => if i.val == 0 then X else if i.val == 1 then A else B)

def members {e k} (s : Shallow.Value (linked t ok q e).development k unary) (A : HOL.Pointed) :
    A.carrier → Bool :=
  let δ : TyEnv 1 := fun _ => A
  cast (Sets.carrier (linked t ok q e).prepared.sets δ (.param 0)) (s.apply δ)

def plane (A B : HOL.Pointed) : A.carrier × B.carrier → Bool :=
  let δ : TyEnv 2 := fun i => if i.val == 0 then A else B
  cast (Sets.carrier (linked t ok q .test50).prepared.sets δ pairTy) ((test50 t ok q).apply δ)

def product (A B : HOL.Pointed) (s : A.carrier → Bool) (xs : List B.carrier) :
    A.carrier × B.carrier → Bool :=
  let δ : TyEnv 2 := fun i => if i.val == 0 then A else B
  let k := (linked t ok q .test51).prepared.sets
  cast (Sets.carrier k δ pairTy)
    ((test51 t ok q).apply δ (cast (Sets.carrier k δ (.param 0)).symm s) xs)

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Basic

namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Chain
open scoped Shallow

/-- The first annotation in the pinned chain follows the head.
The cons declaration retains its scoped backend representations. -/
def query := lem_files% [
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
    declare ascii_rep function (::) = `cons`
    declare hol target_rep function cons = infix `::`
    declare isabelle target_rep function cons = infix `#`",
  "num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val natFromNumeral : numeral -> nat
    instance (Numeral nat) let fromNumeral n = natFromNumeral n end",
  "exps.lem" => "open import List Num
let test8 = 1::(2:nat)::[3;4;5;]"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

include ok in
theorem checked : (Lem.Standard.linkFiles t query.val).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standard t (checked t ok)

theorem linked_ok : Lem.Standard.linkSources t _ = .ok (linked t ok) :=
  query.standard_ok (checked t ok)

def test8 := (Shallow.value? (linked t ok).development ["Exps","test8"] ⟨0, .list .nat⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Chain

namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Pats3
open scoped Shallow
open Core

/-- The two unsigned, doubly restricted universals from
`tests/backends/pats3.lem` at the same revision. No imports are needed. -/
def query := lem_files% ["pats3.lem" =>
"let test54 P l = forall (y MEM l) ((a,b) MEM l). P y a b \nlet test55 P l = forall (y MEM l) ((a,_) MEM l). P y a "]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

include ok in
theorem checked : (Lem.Standard.linkFiles t query.val).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standard t (checked t ok)

theorem linked_ok : Lem.Standard.linkSources t _ = .ok (linked t ok) :=
  query.standard_ok (checked t ok)

def scheme (args : Ty 2) : Scheme :=
  ⟨2, .arr (.arr Basic.pairTy args) (.arr (.list Basic.pairTy) .bool)⟩

def test54 := (Shallow.value? (linked t ok).development ["Pats3","test54"]
  (scheme (.arr (.param 0) (.arr (.param 1) .bool)))).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def test55 := (Shallow.value? (linked t ok).development ["Pats3","test55"]
  (scheme (.arr (.param 0) .bool))).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

variable (A B : HOL.Pointed)

def both : (A.carrier × B.carrier → A.carrier → B.carrier → Bool) →
    List (A.carrier × B.carrier) → Bool :=
  (test54 t ok).apply (fun i => if i.val == 0 then A else B)

def first : (A.carrier × B.carrier → A.carrier → Bool) →
    List (A.carrier × B.carrier) → Bool :=
  (test55 t ok).apply (fun i => if i.val == 0 then A else B)

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Pats3
