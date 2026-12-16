module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Snapshot

open TypedBranch TypedBranch.Skeleton
open Silmaril.Logic.Smt (SE readForms)
open GuardBinding (natural)
open GuardBinding.Semantics.Decision (wireName minName maxName)

inductive Assignment where
  | int (value : Option Int)
  | bool (value : Bool)
  | specified (value : Int)

structure Sample where
  capture : Capture
  commonRead : Int
  extracted : Int
  assignments : List (String × Assignment)

def integer : SE → Option Int
  | .atom x => x.toInt?
  | _ => none

def entry (a : MemoryAssertions.Capture) : SE → Option (Nat × String × Assignment)
  | .list [id, .atom kind, x] => do
    let i ← natural id
    let (d, []) ← a.app i | none
    let some sort := a.sorts[d.range]? | none
    if d.op != "uninterpreted" then none else
    let v ← match kind, sort, x with
      | "int", .int, .atom "unobserved" => some (.int none)
      | "int", .int, x => (Assignment.int ∘ some) <$> integer x
      | "bool", .bool, .atom "true" => some (.bool true)
      | "bool", .bool, .atom "false" => some (.bool false)
      | "specified", s, x => if s == ExactRf.vint then Assignment.specified <$> integer x else none
      | _, _, _ => none
    return (i,d.name,v)
  | _ => none

def decode (input : String) : Option Sample := do
  if input.utf8ByteSize > 128 * 1024 then none else pure ()
  let [.list (.atom "lifetime-spine-assertions-v3" :: fields)] ← readForms input.toUTF8.data.toList | none
  let .list [.atom "sample", .atom "enumerator-sat-0-before-extraction", x, y, .list rows] :: fs :=
    fields.reverse | none
  let c ← Assertions.decodeFields fs.reverse
  let entries ← rows.mapM (entry c.ast)
  let constants := (List.range c.ast.terms.size).filter fun i =>
    (c.ast.app i).any (fun (d,args) => d.op == "uninterpreted" && args.isEmpty)
  let values := entries.map Prod.snd
  let names := values.map Prod.fst
  if entries.map Prod.fst != constants || names.eraseDups != names then none else pure ()
  return ⟨c,← integer x,← integer y,values⟩

/-- Override only the observations in this sample. Missing integer readings
come from an arbitrary extension, not model completion or a chosen value. -/
def Sample.valuation (s : Sample) (base : ReturnJoin.Valuation) (aid : Nat) : ReturnJoin.Valuation :=
  let g := base.rf.guard
  let guard := { g with
    int := fun n => match s.assignments.lookup n with
      | some (.int (some z)) => z | _ => g.int n,
    bool := fun n => match s.assignments.lookup n with
      | some (.bool b) => b | _ => g.bool n,
    loaded := fun n => match s.assignments.lookup n with
      | some (.specified z) => .specified z | _ => g.loaded n }
  let pnvi := { base.rf.pnvi with guard := guard }
  let write := { base.rf.write with pnvi := pnvi }
  let rf := { base.rf with
    write := write
    rval := fun i => if i = aid then .base (.integer (.specified s.commonRead)) else base.rf.rval i }
  { base with rf := rf }

/-- Only the four inactive wrap locals may lack strict model readings. -/
def Sample.supports (s : Sample) (names : Converter.Names) : Bool :=
  let inactive := [names.unsignedR, names.unsignedDelta, names.signedR, names.signedDelta].map wireName
  s.assignments.all fun (name,v) => match v with
    | .int none => inactive.contains name
    | _ => true

def Sample.min (s : Sample) (base : ReturnJoin.Valuation) (aid : Nat) : Int :=
  (s.valuation base aid).rf.guard.int (wireName minName)

def Sample.max (s : Sample) (base : ReturnJoin.Valuation) (aid : Nat) : Int :=
  (s.valuation base aid).rf.guard.int (wireName maxName)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Snapshot
