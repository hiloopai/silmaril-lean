module

public import Silmaril.Logic.Lem.Library.Lists.Extra.Literal.Thms
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
public import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! # Parsed List.index and List_extra.nth with logical Standard imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index
open Core Elaboration Structural
open scoped Shallow
set_option maxRecDepth 60000

/-- Selected declarations from the Lem library at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def imports := lem_files% ["bool.lem" =>
"val not : bool -> bool
let not b = match b with | true -> false | false -> true end",
"basic_classes.lem" =>
"class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`
declare isabelle target_rep function unsafe_structural_equality = infix `=`",
"num.lem" =>
"open import Bool Basic_classes
class inline ( Numeral 'a )
  val fromNumeral : numeral -> 'a
end
class ( NumMinus 'a )
  val (-) [`numMinus`] : 'a -> 'a -> 'a
end
val natFromNumeral : numeral -> nat
declare hol      target_rep function natFromNumeral x = (``x : nat)
declare isabelle target_rep function natFromNumeral n = (``n : nat)
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
val natEq : nat -> nat -> bool
let inline natEq = unsafe_structural_equality
instance (Eq nat)
  let (=) = natEq
  let (<>) n1 n2 = not (natEq n1 n2)
end
val natMinus : nat -> nat -> nat
declare hol      target_rep function natMinus = infix `-`
declare isabelle target_rep function natMinus = infix `-`
instance (NumMinus nat)
  let (-) = natMinus
end",
"maybe.lem" =>
"type maybe 'a =
  | Nothing
  | Just of 'a",
"assert_extra.lem" =>
"val failwith: forall 'a. string -> 'a"]

/-- Both unguarded definitions and their prover directives. The message
between the nth declarations in the pin has foldl1 as its subject. -/
def files := lem_files% ["list.lem" =>
"open import Maybe Basic_classes Num
val index : forall 'a. list 'a -> nat -> maybe 'a
let rec index l n = match l with
  | []      -> Nothing
  | x :: xs -> if n = 0 then Just x else index xs (n-1)
end
declare termination_argument index = automatic
declare isabelle target_rep function index = `index`
declare {ocaml;hol} rename function index = list_index",
"list_extra.lem" =>
"open import Maybe List Assert_extra
val nth : forall 'a. list 'a -> nat -> 'a
let nth l n = match index l n with Just e -> e | Nothing -> failwith \"List_extra.nth\" end
declare hol      target_rep function nth l n = `EL` n l
declare isabelle target_rep function nth     = `List.nth`"]

noncomputable section
open Recursion.Spine

abbrev elt : Ty 1 := .param 0
abbrev result := Maybe.Source.nominal 0
abbrev indexType : Ty 1 := elt.list.arr (Ty.nat.arr result)
abbrev nthType : Ty 1 := elt.list.arr (Ty.nat.arr elt)
abbrev ctorTy : Ty 1 := (Maybe.header []).self Datatype.Adapter.anchor 0

variable (isa : Bool)

def project := imports.standardWith (Extra.Literal.target isa) (some Standard.fullPredicates)
  (by cases isa <;> lem_rfl)

abbrev world := (project isa).development.world
abbrev types := (project isa).prepared.types
def runtime : @Model (types isa) (world isa).frag :=
  (world isa).runtimeAt (project isa).development.files.extension.types_eq

def file := files.val[0]?.get (by lem_rfl)
def fuel := 4 * file.source.utf8ByteSize + 1
def hooks := (project isa).prepared.hooks.forward (project isa).development.files.extension

def layout :=
  let s := fileScope (project isa).development.exports (world isa) file "List"
  (Shallow.success (layoutWith (hooks isa).plan (Extra.Literal.target isa)
    (Elaboration.origin file) fuel s file.decls) (by cases isa <;> lem_rfl)).val.val

/-- Retain the original recursive declaration and the preceding lexical scope. -/
def job := ((layout isa).2.findSome? fun j => match j with
  | .install s ⟨_, .value (.recursive _ [b])⟩ _ => some (s, b)
  | _ => none).get (by cases isa <;> lem_rfl)

def go (ps : List String) :=
  synthUsing (world isa) ((hooks isa).runGroup (world isa) rfl rfl) (job isa).1.visible ps fuel

/-- Both arms are checked by the surrounding expression policy. -/
def origin := (Shallow.success (elaborateWith (world isa) (job isa).1 (go isa) (job isa).2)
  (by cases isa <;> lem_rfl)).val

abbrev Shape := Σ n, Ty n × Ty n
def shape : Shape := ⟨_, (origin isa).elt, (origin isa).sig.result⟩
theorem shape_eq : shape isa = ⟨1, elt, indexType⟩ := by cases isa <;> lem_rfl

/-- The source recursion at the verified type indices. -/
def arms : Arms (world isa).frag elt indexType :=
  cast (congrArg (fun s : Shape => Arms (world isa).frag s.2.1 s.2.2) (shape_eq isa)) (origin isa).arms

def body (q : Compiled (arms isa)) := q.body (world isa).data (world isa).lists

abbrev groups := (project isa).prepared.groups

def family := ((groups isa).families[0]?).get (by cases isa <;> lem_rfl)
def prior := (family isa).schema.header.old
theorem header_eq : (family isa).schema.header = Maybe.header (prior isa) := by cases isa <;> lem_rfl

def checked : Source.Checked (groups isa) (Maybe.header (prior isa)) (Maybe.group (prior isa)) :=
  ⟨family isa, by cases isa <;> lem_rfl, by cases isa <;> lem_rfl, header_eq isa,
    Source.shape_injective (by cases isa <;> lem_rfl)⟩

/-- Align the empty size vector of the allocated option with the one
produced by erasing the source specification. -/
def repAt {old : List TypeCtor} {D : TypeModel} (h : (Maybe.group old).Realizes D)
    (ν : Fin 0 → Nat) (δ : TyEnv 1) : Option (δ 0).carrier ≃ Val δ ((Maybe.header old).self ν 0) :=
  (Maybe.view h δ).symm.trans (Equiv.cast (congrArg (fun s => Val δ ((Maybe.header old).self s 0))
    (Subsingleton.elim Fin.elim0 ν)))

def rep (δ : TyEnv 1) : Option (δ 0).carrier ≃ Maybe.Source.Input (types isa) (k := 0) δ :=
  repAt (checked isa).law Source.sizes (Maybe.Source.params (types isa) (k := 0) δ)

/-- Candidate for the fresh index symbol in the allocated carriers. -/
def solution : @Model (types isa) (decl indexType)
  | _, .fresh, δ => fun (xs : List (δ 0).carrier) (n : Nat) => rep isa δ xs[n]?

end
end Silmaril.Logic.Lem.Library.Lists.Index
