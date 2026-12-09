module

public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Defs
public import Silmaril.Cerberus.Bmc.SameLoc.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScalarParamInit

open Core Preexec PreexecCat ConcreteRC11

variable {σ : Type} {M : MemoryModel}

/-- One typed Core procedure parameter and its matching object type from `funinfo`.
This slice has no other parameters or global prefix. -/
structure Parameter where
  binder : Sym
  type : BaseType
  objectType : Ctype

/-- Supplied interpretation of the scalar allocation and fresh specified integer,
indexed by the parameter declaration. These are not computed from the symbol.
The record does not establish the source Z3 sort, range or allocation constraints. -/
structure ScalarInputs (_ : Parameter) where
  allocation : Nat
  base : SameLoc.Address
  byteSize : Nat
  alignment : Nat
  specifiedInteger : Int
  size_pos : 0 < byteSize
  alignment_pos : 0 < alignment

structure Row where
  parameter : Parameter
  input : ScalarInputs parameter

/-- Reserve zero for this singleton prefix, independently of the source fresh allocator. -/
def initId : ActionId := 0

def Row.entry (_ : Row) : CoreActionMetadata.Entry := ⟨initId, .pos, .store .na⟩

def Row.action (r : Row) : Preexec.Action σ :=
  ⟨r.entry.id, r.entry.polarity, fun _ => true, reprStr r.entry.form⟩

def Row.event (r : Row) : Event := ⟨.initial, r.entry.form⟩

/-- Both the parameter binding and the emitted store use this same allocation/base pair. -/
def Row.pointer (r : Row) : Nat × SameLoc.Address := (r.input.allocation, r.input.base)

/-- Evaluated endpoint arithmetic only, once the base and size are supplied. -/
def Row.span (r : Row) : SameLoc.Span :=
  ⟨r.pointer.2, ⟨r.pointer.2.index + (r.input.byteSize : Int) - 1⟩⟩

/-- `z3_param` followed by `do_actions_param`/`do_create`, restricted to a
single plain signed `int` object annotation on an object-pointer parameter.
The resulting singleton is a specified, non-atomic initialization store. -/
def project (p : Parameter) (in_ : ScalarInputs p) : Option Row :=
  match p.type, p.objectType with
  | .object .pointer, .mk _ (.basic (.integer (.signed .int))) => some ⟨p, in_⟩
  | _, _ => none

/-- `do_file` without globals: body actions followed by parameter actions,
with the parameter × body order candidates *before* the body's own order.
For the source reading, zero must be fresh in the body. -/
def Row.source (r : Row) (s : SourceInput σ) : SourceInput σ :=
  { s with
    actions := s.actions ++ [r.action]
    threadOf := fun id => if id = initId then s.initialThread else s.threadOf id
    order := s.actions.map (fun a => (initId, a.id)) ++ s.order }

/-- After `mk_preexec`, the parameter belongs to the initial partition. -/
def Row.attach (r : Row) (p : Preexecution σ) : Preexecution σ :=
  { p with initialActions := r.action :: p.initialActions }

structure Generated (σ : Type) where
  row : Row
  body : CoreActionMetadata.Generated σ

def Generated.preexec (g : Generated σ) : Preexecution σ := g.row.attach g.body.preexec

def Generated.entries (g : Generated σ) : List CoreActionMetadata.Entry :=
  g.row.entry :: g.body.rows.map Prod.snd

/-- Only the initial tag is derived in this table; ordinary tags remain inputs
for the existing concrete witness adapter. -/
def Generated.event (g : Generated σ) (thread : Vertex g.body.preexec → Nat)
    (v : Vertex g.preexec) : Event :=
  Fin.cases g.row.event (fun i => ⟨.ordinary (thread i), (g.body.entry i).form⟩) v

/-- Use the generated event table; the finite witness cells are still inputs. -/
def Generated.candidate (g : Generated σ) (thread : Vertex g.body.preexec → Nat)
    (sameLoc : Cat.Matrix (ids g.preexec).length) (rfInv : Vertex g.preexec → Vertex g.preexec)
    (clock : Vertex g.preexec → Int) (value : BaseWitness.ValueFacts (ids g.preexec).length) :
    Candidate (ids g.preexec).length :=
  ⟨g.event thread, sameLoc, rfInv, clock, value⟩

/-- Generate a true initial store from the parameter and checked ordinary
metadata from the actual Core body, without accepting an initial action row. -/
def generate {a : Type} (p : Parameter) (in_ : ScalarInputs p)
    (ρ : CoreGuard.Bindings Sym σ) (e : Expr M a BaseType Sym) (deps : DependencyCandidates) :
    Option (Generated σ) := do
  let row ← project p in_
  let body ← CoreOccurrenceIds.generate ρ e deps
  return ⟨row, body⟩

end Silmaril.Cerberus.Bmc.ScalarParamInit
