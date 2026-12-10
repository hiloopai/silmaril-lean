module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Thms
public import Silmaril.Logic.HOL4.FromLem.Basic.Examples
import Silmaril.Logic.Lem.Directives.Linker.Agreement
import all Silmaril.Logic.Lem.Shallow.Notation

@[expose] public section

/-! # Checking a continuation of the observed function comparison -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Client

open Lem Source
open scoped Lem.Shallow

def client := lem_files% ["client.lem" => "open import Basic_classes Observe
assert composed : sameFunction (fun (b : bool) -> unsafe_structural_equality (b, true) (true, true)) (fun b -> b)
assert different : sameFunction (fun (b : bool) -> unsafe_structural_equality (b, false) (true, true)) (fun b -> b)"]

variable (B : (D : Core.TypeModel) → Elaboration.Basis D) {D : Core.TypeModel}
  (q : @Sugar.Full D _ (B D).reference)

def program := client.after (Source.Checked.linked B q) (Source.Checked.hooks B q) (by lem_rfl)

theorem program_ok :
    Elaboration.linkAfter (Source.Checked.hooks B q) (Source.Checked.linked B q).development client.val =
      .ok (program B q).development := client.after_ok _ _

attribute [local irreducible] program

def label (v : Bool) :=
  Shallow.namedClaim (program B q).development ["Client", if v then "composed" else "different"]
    (by cases v <;> lem_rfl)

def route : Mapping.Route := ⟨functionKey, ⟨"observe", "sameFunction"⟩, .generated⟩
def plan : Mapping.Plan := ⟨[route], by decide⟩

variable {O : TypeOps} (L : Library O)

abbrev world := (program B q).development.world
abbrev symbols := fragment plan (world B q) L (functionDecl L).target

open Lem.Library.Basic (Op)

def eqRef := (Shallow.value? (program B q).development Op.structural.key Op.structural.scheme).get (by lem_rfl)
def same := (Shallow.value? (program B q).development functionKey functionScheme).get (by lem_rfl)

theorem wrapper_key : (same B q).key = route.source := by lem_rfl
theorem eq_key : (eqRef B q).key = Op.structural.key := by lem_rfl

def wrapper : Mapping.Visible plan (world B q) L (functionDecl L).target functionScheme :=
  ⟨(same B q).symbol, route, .head _, (congrArg (world B q).lookup (wrapper_key B q).symm).trans (same B q).found,
    (functionDecl L).scheme.covers, (functionDecl L).declared⟩

def expression {F : Core.Fragment} (c : F.Const functionScheme) (e : F.Const Op.structural.scheme)
    (m : F.Const pairScheme) (v : Bool) : Elaboration.ClosedBool F :=
  let call : Core.Ref F 0 := ⟨_, c, fun _ => .bool⟩
  let eq : Core.Ref F 0 := ⟨_, e, fun _ => .prod .bool .bool⟩
  let mk : Core.Ref F 0 := ⟨_, m, fun _ => .bool⟩
  .app (.app (.global call) (.lam (.app (.app (.global eq)
    (.app (.app (.global mk) (.var 0)) (.bool v))) (.app (.app (.global mk) (.bool true)) (.bool true)))))
    (.lam (.var 0))

def shape (v : Bool) : Elaboration.ClosedBool (symbols B q L) :=
  expression (.named (wrapper B q L))
    (.equality (eqRef B q).symbol ((congrArg (world B q).lookup (eq_key B q).symm).trans (eqRef B q).found)) (.pair rfl) v

def body (v : Bool) := (shape B q L v).map (forget plan (world B q) L (functionDecl L).target)

/-- The original caller, its argument under the binder and both tuples
agree as typed syntax. No comparison of runtime values is involved. -/
theorem parsed (v : Bool) : (label B q v).claim.term = body B q L v :=
  Core.Term.erase_injective ((Directives.Linker.sameSyntaxWith (world B q).symbolEq _ _).get
    (by cases v <;> lem_rfl)).down

def checked (v : Bool) : Annotated plan L (functionDecl L).target (label B q v).claim.term :=
  ⟨shape B q L v, (parsed B q L v).symm⟩

private theorem matched (v : Bool) (t : Elaboration.ClosedBool (world B q).frag) (h : body B q L v = t) :
    check plan L (functionDecl L).target ((program B q).development.files.extension.trackKeys fun _ _ => none) t =
      some ⟨shape B q L v, h⟩ := by subst t; lem_rfl

/-- The executable checker returns this exact annotated term. -/
theorem accepted (v : Bool) :
    checkClaim plan L (functionDecl L).target (program B q).development (label B q v).claim =
      some (checked B q L v) :=
  matched B q L v _ (parsed B q L v).symm

def bools : Fin 2 → Ty O 0 := fun _ => .bool

def native (v : Bool) : Sentence (functionDecl L).target :=
  let d := functionDecl L
  let mk := (Product.mkT L .bool .bool).map d.inclusion
  let eq := eqT (Product.prod L .bool .bool)
  hol4%[[d.ref bools] (fun b => [eq] ([mk] b [.bool v]) ([mk] [.bool true] [.bool true])) (fun b => b)]

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Client
