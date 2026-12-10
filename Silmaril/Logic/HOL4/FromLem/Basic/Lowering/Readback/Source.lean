module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Examples
import all Silmaril.Logic.Lem.Shallow.Standard

@[expose] public section

/-! # The Observe and Client assertions under the combined Lem linker -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem
open Lem.Library.Basic (Op)
open Lem.Standard.VerifiedTargets.Emitted (Fields typeFields)
open scoped Lem.Shallow

def files := Source.files.val ++ Client.client.val

variable (q : (D : Core.TypeModel) → Lem.Standard.Predicates D)

def batch := (Shallow.success (Lem.Standard.linkFiles .hol files (some q)) (by lem_rfl)).val

theorem linked : Lem.Standard.linkFiles .hol files (some q) = .ok (batch q) :=
  (Shallow.success _ _).property

attribute [local irreducible] batch

abbrev build := (batch q).2

def label (call v : Bool) : String :=
  if call then (if v then "composed" else "different") else (if v then "yes" else "no")

def claimKey (call v : Bool) : Elaboration.Key :=
  [if call then "Client" else "Observe", label call v]

def claim (call v : Bool) :=
  Shallow.namedClaim (build q) (claimKey call v)
    (by cases call <;> cases v <;> lem_rfl)

def structural := (Shallow.value? (build q) Op.structural.key Op.structural.scheme).get (by lem_rfl)
def same := (Shallow.value? (build q) Source.functionKey Source.functionScheme).get (by lem_rfl)

def bitfun : Core.Ty 0 := .arr .bool .bool

/-- Ground instances in both clients. Lookup resolves the source identities
without comparing values of either pair type. -/
def instances (w : Elaboration.World) (f : w.frag.Const Source.functionScheme)
    (eq : w.frag.Const Op.structural.scheme) : List (Core.Ref w.frag 0) :=
  [⟨Source.functionScheme, f, fun _ => .bool⟩,
   ⟨Op.structural.scheme, eq, fun _ => .prod .bool .bool⟩,
   ⟨Op.structural.scheme, eq, fun _ => .prod bitfun .bool⟩,
   ⟨pairScheme, w.data _ .pair, fun _ => .bool⟩,
   ⟨pairScheme, w.data _ .pair, Core.args₂ bitfun .bool⟩]

def refs := instances (build q).world (same q).symbol (structural q).symbol

/-- The native reader keeps the nested redex in Observe's right operand. -/
def fields (call v : Bool) : Fields :=
  let binary (thy name : String) (A : Core.Ty 0) (x y : Fields) : Fields :=
    ["app", "app", "const", thy, name] ++ typeFields A ++ x ++ y
  let a := if call then .bool else bitfun
  let prod := Core.Ty.prod a .bool
  let pair := binary "pair" "," (.arr a (.arr .bool prod))
  let eq := binary "min" "=" (.arr prod (.arr prod .bool))
  let id := ["abs", "bool", "bound", "0"]
  let cmp := eq (pair (if call then ["bound", "0"] else id) [if v then "true" else "false"])
    (pair (if call then ["true"] else ["abs", "bool", "app"] ++ id ++ ["bound", "0"]) ["true"])
  let body := if call then binary "observe" "sameFunction" (.arr bitfun (.arr bitfun .bool))
    (["abs", "bool"] ++ cmp) id else cmp
  ["hol", "claim", if call then "clientAuxiliary" else "observeAuxiliary", label call v, "bool"] ++ body

variable {O : TypeOps} (L : Library O)

def inspect (call v : Bool) (xs : Fields) :=
  readClaim Client.plan L (Source.functionDecl L).target (claim q call v) (refs q) xs

def checked (call v : Bool) :=
  (inspect q L call v (fields call v)).get (by cases call <;> cases v <;> lem_rfl)

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
