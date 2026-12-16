module

public import Silmaril.Compiler.C.CLifting.Thms
public import Silmaril.SSA.SimpleProfiles.Nominal.Thms
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Syntax

/-! # Body sorts for the SQLite C2 lowerings

The function declarations alone omit the branch predicate, aggregate
lvalues, journal pointer, size snapshot and decayed helper. Inspect every
expression and binding in the supported Ail fragment. Other nodes reject.
-/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting.Views

open Cerberus Cerberus.Ail Compile.C SSA.SimpleProfiles
open SSA.SQLite.CallsABI.Nominal (LocalTy View Ty Record)

def query (q : Query) : SSA.SQLite.CallsABI.Nominal.Dialect :=
  ⟨Signatures.query q, [], false⟩

def length := Nominal.length.locals

/-- The file header refers to a forward declaration. Its layout does not
authorize a downcast to the journal used by the SSA profile. -/
def fileLayout : Record :=
  ⟨"sqlite3_file", ⟨8, 8⟩, [⟨"pMethods", 0, .scalar (.ptr "sqlite3_io_methods")⟩]⟩

def size : SSA.SQLite.CallsABI.Nominal.Dialect where
  body := { Signatures.size with
    types := [.ptr "sqlite3_file", .ptr "sqlite3_io_methods"] ++ Nominal.fileSize.spec.types }
  layouts := fileLayout :: Nominal.fileSize.records

/-- The direct function designator and its decay use the named prototype.
The extra sort is not a parameter and admits no indirect call. -/
def enter : SSA.SQLite.CallsABI.Nominal.Dialect where
  body := { Nominal.enter.spec with types := .fnptr "pthread_mutex_lock" :: Nominal.enter.spec.types }
  layouts := Nominal.enter.records

/-- Signedness affects C evaluation. Local integer sorts describe storage
bits. A void expression needs no base sort. -/
def sorts? : CType → Option (List LocalTy)
  | .void => some []
  | .int 4 _ => some [.atom .i32]
  | .int 8 _ => some [.atom .i64]
  | .ptr t => (Signatures.pointee? t).map fun tag => [.atom (.ptr tag)]
  | .agg t => (Signatures.pointee? t).map fun tag => [.record tag]
  | _ => none

def prototype? : Ctype → Option SSA.SQLite.CallsABI.Nominal.Sig
  | .mk _ (.function ret ps false) => do
    let params ← ps.mapM (fun p => Signatures.scalar? p.2.1)
    let result ← Signatures.scalar? ret.2
    return ⟨params, some result⟩
  | _ => none

/-- Check both annotations at a direct call against the actual declaration. -/
def callee? (a : TypedProgram) (f : TypedExpression) : Option LocalTy := do
  let .functionDecay id := f.node | none
  let .ident sym := id.node | none
  let d ← Signatures.declaration? a sym
  let .foreign name := d.target | none
  let .func declared := typeOf id | none
  let .ptr decayed := typeOf f | none
  guard (prototype? declared = some d.sig ∧ prototype? decayed = some d.sig)
  return .atom (.fnptr name)

/-- Budget exhaustion rejects. The conditional contributes the predicate
needed by the branch in addition to its C expression types. -/
def expressionTypes? (a : TypedProgram) : Nat → TypedExpression → Option (List LocalTy)
  | 0, _ => none
  | k+1, e => do
    let here ← sorts? (typeOf e)
    let recurs := expressionTypes? a k
    let nested ← match e.node with
      | .const _ | .ident _ => some []
      | .rvalue p | .unary _ p | .memberof p _ => recurs p
      | .memberofptr p _ => do
        let .ptr t := typeOf p | none
        let tag ← Signatures.pointee? t
        pure (.record tag :: (← recurs p))
      | .cast _ t p => do pure ((← sorts? (ofCtype t)) ++ (← recurs p))
      | .assign l r => do pure ((← recurs l) ++ (← recurs r))
      | .cond p (some l) r => do pure (.i1 :: (← recurs p) ++ (← recurs l) ++ (← recurs r))
      | .call f args => do pure ((← callee? a f) :: (← args.mapM recurs).flatten)
      | _ => none
    return here ++ nested

def bodyTypes? (a : TypedProgram) : Option (List LocalTy) := do
  let [(_, fd)] := a.2.functionDefinitions | none
  let .block bindings stmts := fd.body.node | none
  let vars ← bindings.mapM (fun b => sorts? (ofCtype b.2.2.2.2))
  let expr := expressionTypes? a 12
  let terms ← stmts.mapM fun s => match s.node with
    | .return_ e | .expr e => expr e
    | .declaration ds => (ds.filterMap Prod.snd).mapM expr |>.map List.flatten
    | _ => none
  return (vars.flatten ++ terms.flatten).eraseDups

/-- The original declaration is checked before the projected view can
be used. This test also rejects a missing intermediate sort. -/
def Checked (d : SSA.SQLite.CallsABI.Nominal.Dialect) (a : TypedProgram) : Prop :=
  Signatures.Matches d.body a ∧ d.WF ∧
    (bodyTypes? a).any (fun ts => ts.all (d.allows .typed)) = true

instance (d : SSA.SQLite.CallsABI.Nominal.Dialect) (a : TypedProgram) :
    Decidable (Checked d a) := by unfold Checked Signatures.Matches; infer_instance

end Silmaril.Compiler.C.CLifting.Views
