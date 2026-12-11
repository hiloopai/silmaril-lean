module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # The prover selections of String_extra.stringCompare

Lem 3802cb0, library/basic_classes.lem line 86 and string_extra.lem lines 130–134.
See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Compare
open Core Shallow
set_option maxRecDepth 40000

def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT",
  "string_extra.lem" => "open import Basic_classes
val stringCompare : string -> string -> ordering

(* TODO: *)
let inline stringCompare x y = EQ (* XXX: broken *)
let inline {ocaml} stringCompare = defaultCompare"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
def linked := files.standard t (by rcases on with rfl | rfl <;> lem_rfl)
theorem linked_ok : Standard.linkSources t _ = .ok (linked t on) :=
  files.standard_ok (by rcases on with rfl | rfl <;> lem_rfl)

abbrev orderTy : Ty 0 := .named Directives.Linker.OrderingTokens.head Datatype.Adapter.anchor Ty.param
abbrev ordScheme : Scheme := ⟨0, orderTy⟩
/-- Retain the exact nominal argument vectors used in the signature.
The constructor and the written result can use different empty vectors. -/
def result? (w : Elaboration.World) : Option (Ty 0) := do
  let c ← w.lookup ["String_extra", "stringCompare"]
  if h : c.1.arity = 0 then
    match h ▸ c.1.body with
    | .arr _ (.arr _ b) => some b
    | _ => none
  else none

def result := (result? (linked t on).development.world).get (by rcases on with rfl | rfl <;> lem_rfl)
theorem result_eq : result t on = orderTy := by
  rcases on with rfl | rfl <;> decide +kernel

abbrev res (a : Ty 0) := Scalar.string.arr (Scalar.string.arr a)
abbrev cmpScheme : Scheme := ⟨0, res (result t on)⟩

/-- The allocated constructor, independent of the String_extra definition. -/
def equal := (value? (linked t on).development ["Basic_classes", "EQ"] ordScheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def symbol := (value? (linked t on).development ["String_extra", "stringCompare"] (cmpScheme t on)).get
  (by rcases on with rfl | rfl <;> lem_rfl)

attribute [local irreducible] linked symbol equal
abbrev D := (linked t on).prepared.types
abbrev Str := @Val 0 (D t on) Fin.elim0 Scalar.string

/-- The comparison specification in the same typed fragment. -/
def constant {F : Fragment} (c : F.Const ordScheme) {a : Ty 0} (eq : orderTy = a) :
    Term F Fin.elim0 (res a) :=
  .lam (.lam ((Ref.mk ordScheme c Ty.param).term (orderTy.subst_id.trans eq)))

def comparator : Term (linked t on).development.world.frag Fin.elim0 (cmpScheme t on).body :=
  (Ref.mk (cmpScheme t on) (symbol t on).symbol Ty.param).term (cmpScheme t on).body.subst_id

def tie := constant (equal t on).symbol (result_eq t on).symm

def model : Interpretation (linked t on).development.world.frag :=
  ⟨D t on, (linked t on).development.world.runtimeAt (linked t on).development.files.extension.types_eq⟩

end Silmaril.Logic.Lem.Library.Strings.Compare
