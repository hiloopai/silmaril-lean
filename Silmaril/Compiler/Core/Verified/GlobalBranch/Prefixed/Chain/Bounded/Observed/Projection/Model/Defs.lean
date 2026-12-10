module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Defs
public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Model

open TypedProfile (Wire fields)
open Silmaril.TaggedCodec.Codec (nat int str list)
open Silmaril.Formats.SExpEncoding (parseTagged? printTagged)
open Preexec PreexecCat WitnessSmt

/-- AST and constructor declaration in one process. Neither is an aid. -/
structure Event where
  ast : Nat
  ctor : Nat
  deriving DecidableEq

structure Selector where
  decl : Nat
  argument : Event
  result : Event
  deriving DecidableEq

structure Allocation where
  id : Nat
  term : Nat
  base : Int
  bytes : Nat
  alignment : Nat

structure Cell where
  prov : Int
  index : Int
  offset : Int
  base : Int
  last : Int
  value : Option Int
  selector : Option Selector
  deriving DecidableEq

structure Source where
  aid : Nat
  tid : Int
  read : Bool
  predicate : Nat
  ptr : Nat
  payload : Nat
  event : Event
  clock : Int
  cell : Option Cell
  deriving DecidableEq

structure Pair where
  ends : Edge
  loc : Bool
  rf : Bool
  deriving DecidableEq

structure Sample where
  session : String
  owner : String
  count : Nat
  allocation : Allocation
  inverse : Nat
  constructors : List Nat
  rows : List Source
  pairs : List Pair
  reported : Edges
  returned : Int

def bit : Wire → Option Bool
  | .tag "$true" 0 _ => some true
  | .tag "$false" 0 _ => some false
  | _ => none

def event (w : Wire) : Option Event := do
  let [a,d] ← fields "event" w | none
  return ⟨← nat.dec a,← nat.dec d⟩

def specified (w : Wire) : Option Int := do
  let [i] ← fields "specified" w | none
  int.dec i

def cell (scope : String) (w : Wire) : Option Cell := do
  let [ptr,o,b,m,v,s] ← fields "active" w | none
  let [p,i] ← fields "ptr_pnvi" ptr | none
  let value ← if let some [] := fields "unspecified" v then some none else specified v |>.map some
  let selector ← if let some [] := fields "write" s then some none else do
    let [k,d,a,r] ← fields "select" s | none
    guard (printTagged k == scope)
    pure (some (⟨← nat.dec d,← event a,← event r⟩ : Selector))
  return ⟨← int.dec p,← int.dec i,← int.dec o,← int.dec b,← int.dec m,value,selector⟩

def source (scope : String) (w : Wire) : Option Source := do
  let [k,i,t,r,g,p,v,e,c,b,x] ← fields "source" w | none
  guard (printTagged k == scope)
  let activity ← if ← bit b then (cell scope x).map some else do
    let [] ← fields "inactive" x | none
    pure none
  return ⟨← nat.dec i,← int.dec t,← bit r,← nat.dec g,← nat.dec p,← nat.dec v,← event e,← int.dec c,activity⟩

/-- A single extraction with no completion, at iteration zero and solver
depth two. Check every repeated scope before erasing it from the table. -/
def parse (input : String) : Option Sample := do
  guard (input.utf8ByteSize ≤ 256*1024)
  let w ← parseTagged? input
  guard (printTagged w ++ "\n" == input)
  let [pin,stage,k,n,alloc,rf,cs,rows,pairs,report,ret] ← fields "prefix_model_v1" w | none
  guard (str.dec pin == some TypedProfile.commit)
  let [] ← fields "generic_sat_before_block_no_completion" stage | none
  let [nonce,owner,.atom "0",.atom "2"] ← fields "scope" k | none
  let [id,term,base,bytes,align,rw] ← fields "allocation" alloc | none
  guard (← bit rw)
  let scope := printTagged k
  let ps ← (← fields "$list" pairs).mapM fun pair => do
    let [s,i,j,l,r] ← fields "pair" pair | none
    guard (printTagged s == scope)
    return (⟨(← nat.dec i,← nat.dec j),← bit l,← bit r⟩ : Pair)
  let edges ← (← fields "$list" report).mapM fun edge => do
    let [i,j] ← fields "edge" edge | none
    return (← nat.dec i,← nat.dec j)
  return ⟨← str.dec nonce,printTagged owner,← nat.dec n,
    ⟨← nat.dec id,← nat.dec term,← int.dec base,← nat.dec bytes,← nat.dec align⟩,
    ← nat.dec rf,← (list nat).dec cs,← (← fields "$list" rows).mapM (source scope),
    ps,edges,← specified ret⟩

def Source.active (r : Source) := r.cell.isSome
def Source.selection (r : Source) := r.cell.bind Cell.selector
def Cell.span (c : Cell) : SameLoc.Span := ⟨⟨c.base⟩,⟨c.last⟩⟩

/-- Stronger than the mixed same_loc equation. This profile accesses a
whole signed integer at offset zero within one four-byte allocation. -/
def Cell.valid (a : Allocation) (c : Cell) : Bool :=
  c.prov == a.id && c.index == a.base + c.offset && c.offset == 0 &&
    c.base == c.index && c.last == c.base + 3 && c.last < a.base + a.bytes

def Source.join (r : Source) (x : Row) : Bool :=
  r.aid == x.aid && r.tid == x.tid && r.read == x.load &&
    r.predicate == x.predicate && r.ptr == x.ptr && r.payload == x.payload

def Source.observed (r : Source) : Option Generic.Receipt.Observation := do
  let some c := r.cell | return .inactive
  if r.tid == -1 then
    guard (!r.read && c.value.isNone)
    return .unspecifiedCreate
  let v ← c.value
  return if r.read then .read v else .write v

def Sample.row (m : Sample) (i : Nat) := m.rows.find? (·.aid == i)

def Sample.valid (m : Sample) (session owner : String) (x : Cut) : Bool :=
  m.session == session && session.length == 36 && m.owner == owner && m.count > 0 &&
  m.allocation.id > 0 && m.allocation.bytes == 4 && m.allocation.alignment == 4 &&
  m.allocation.base > 0 && m.allocation.base % 4 == 0 &&
  (m.rows.map Source.aid).isPerm (x.supplied.map Row.aid) &&
  (m.rows.map Source.aid).Nodup && (m.rows.map (·.event.ast)).Nodup &&
  (m.rows.map (·.event.ctor)).isPerm m.constructors && m.constructors.Nodup &&
  !m.constructors.contains m.inverse &&
  m.rows.all fun r => x.supplied.any r.join && r.event.ast != m.allocation.term &&
    x.supplied.all fun t => r.event.ast != t.ptr && r.event.ast != t.predicate && r.event.ast != t.payload

variable {n : Nat}

/-- Invert the returned Event on the whole carrier *before* checking role,
activity, payload or CAT. No expected source or order enters this search. -/
def targets (rows : Fin n → Source) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j => (rows i).selection.any (·.result == (rows j).event)

def Source.reading (r : Source) := r.active && r.read

def resolves (rows : Fin n → Source) (d : Nat) (i : Fin n) : Bool :=
  if (rows i).reading then
    match targets rows i with
    | [j] => (rows j).active && !(rows j).read &&
      (rows i).selection.any (fun s => s.decl == d && s.argument == (rows i).event)
    | _ => false
  else (rows i).selection.isNone

/-- Default to self only for non-reading rows on a resolved table.
All clocks are observed, including the inactive arm’s clock. -/
def choices (rows : Fin n → Source) : Choices n :=
  ⟨fun i => (targets rows i).headD i, fun i => (rows i).clock⟩

def SelectedEvent (rows : Fin n → Source) (d : Nat) (i j : Fin n) : Prop :=
  (rows j).active = true ∧ (rows j).read = false ∧
  ∃ s, (rows i).selection = some s ∧ s.decl = d ∧ s.argument = (rows i).event ∧
    ∀ v, (rows v).event = s.result ↔ v = j

/-- The cached evaluator avoids expanding the transitive closures at each
lookup. It consumes exactly the choices reconstructed from the sample. -/
def passes (x : Fixed n) (z : Choices n) : Bool :=
  (x.witness z).check x.active x.initial &&
    match Cat.Cached.evalChecks (x.env z) Cat.RC11.program with
    | .ok bs => bs.all id
    | .error _ => false

open Generic Core.Dynamics Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Generic.Checked a l tid} {u : Skeleton.Upstream} {es : List Skeleton.Emission}

def location (p : TypedProfile.FileProjection) (s : Layout) (m : Sample) :
    Option (LocationInput p) := do
  let b := m.allocation
  let init ← (← m.row s.init).cell
  let o : Observations := ⟨s.create,s.init,b.id,⟨b.base⟩,b.bytes,b.alignment,
    Skeleton.TargetBounds.low,Skeleton.TargetBounds.high,init.value⟩
  if h : o.Accepted p.global then return ⟨⟨p.global,o,h⟩,rfl⟩
  else none

def agrees (g : Generic.Checked a l tid) (m : Sample) (v : Vertex (preexec a l tid)) (r : Source) :=
  let o := l.evaluated.observed
  r.observed.isSome && r.observed == Receipt.expected g v &&
  r.read == (g.inventory.locKind v).isRead &&
  r.active == activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) v) &&
  (r.cell.map fun c => (c.base,c.last)) == Receipt.expectedSpan (l := l) v &&
  r.cell.all (·.valid m.allocation) && o.allocation == m.allocation.id &&
  o.base.index == m.allocation.base && o.bytes == m.allocation.bytes && o.alignment == m.allocation.alignment

/-- Recompute the entire active matrix on the independently assembled
Lean preexecution. Use the decoded choices, never the reported edges. -/
def predicted (g : Generic.Checked a l tid) (rows : Vertex (preexec a l tid) → Source) :
    List Pair × Edges :=
  let fixed := g.metadata.fixed (valuation a)
  let w := fixed.witness (choices rows)
  let active := (List.finRange _).filter fixed.active
  let cells := active.flatMap fun i => active.map (i,·)
  let edge := fun i j => ((rows i).aid,(rows j).aid)
  (cells.map fun (i,j) => ⟨edge i j,w.sameLoc i j,w.rf i j⟩,
   cells.filterMap fun (i,j) =>
     if w.rf i j && !fixed.initial i && !fixed.initial j then some (edge i j) else none)

variable (k : Receipt.Static g u es) (x : Cut) (session : String) (m : Sample)

/-- The source, carrier and static bijection are fixed independently.
The two role checks identify *readers* only. No RF target is supplied. -/
structure Decoded where
  rows : Vertex (preexec a l tid) → Source
  valid : m.valid session (printTagged (Codec.sym.enc p.reader)) x = true
  covered : (List.ofFn rows).Perm m.rows
  mapped : ∀ i, k.upstreamId i = some (rows i).aid
  aligned : ∀ i, agrees g m i (rows i) = true
  resolved : ∀ i, resolves rows m.inverse i = true
  guardRead : (rows (g.rankVertex a.guardRank)).reading = true
  resultRead : (rows (g.rankVertex a.resultRank)).reading = true
  returned : m.returned = (valuation a).result
  matrix : (predicted g rows).1.Perm m.pairs
  report : (predicted g rows).2.Perm m.reported
  accepted : passes (g.metadata.fixed (valuation a)) (choices rows) = true

def decode : Option (Decoded k x session m) := do
  if valid : m.valid session (printTagged (Codec.sym.enc p.reader)) x = true then
    let table := fun i => (k.upstreamId i).bind m.row
    if total : ∀ i, (table i).isSome = true then
      let rs := fun i => (table i).get (total i)
      if h : (List.ofFn rs).Perm m.rows ∧ (∀ i, k.upstreamId i = some (rs i).aid) ∧
          (∀ i, agrees g m i (rs i) = true) ∧ (∀ i, resolves rs m.inverse i = true) ∧
          (rs (g.rankVertex a.guardRank)).reading = true ∧ (rs (g.rankVertex a.resultRank)).reading = true ∧
          m.returned = (valuation a).result then
        let out := predicted g rs
        if ok : out.1.Perm m.pairs ∧ out.2.Perm m.reported ∧
            passes (g.metadata.fixed (valuation a)) (choices rs) = true then
          return ⟨rs,valid,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,
            ok.1,ok.2.1,ok.2.2⟩
        else none
      else none
    else none
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Model
