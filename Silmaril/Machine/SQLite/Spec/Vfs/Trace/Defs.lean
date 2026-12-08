module

public import Silmaril.Machine.SQLite.Spec.Vfs.Defs
public import Mathlib.Computability.Language
public import Mathlib.Algebra.FreeMonoid.Basic

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SqliteVfs

/-! # Finite traces of typed VFS operations

An `Event N` records one data-plane operation of `Op N` together with the exact
typed reply `op.Resp` it received. A `Trace N` is a finite list of events in
order, and a `TraceSet N` is a set of traces: a trace language over the event
alphabet, ordered by inclusion.

The operations below are the shared vocabulary for trace-level specifications:

* name transport (`Event.mapName`, `Trace.mapName`, `TraceSet.image`,
  `TraceSet.preimage`), which renames VFS names and keeps the reply unchanged;
* subset filters, by a Boolean test (`Trace.filterBy`) or by a decidable
  predicate (`Trace.restrict`), and their lifts to trace sets;
* restriction into the subtype of chosen names (`Trace.toSubtype`), whose
  re-embedding along `Subtype.val` is the filter;
* concatenation of trace sets (`TraceSet.concat`) with unit `TraceSet.unit`.

Traces are plain lists, so the trace monoid is `List` append with `[]`.
Trace sets are `Set (Trace N)`, so the complete lattice is Mathlib's power set
lattice and `TraceSet.toLanguage` identifies them with Mathlib's
`Language (Event N)`; concatenation and transport agree with `Language`'s
multiplication and `Language.map` (see `Trace/Thms.lean`).

Nothing here assumes any closure property (prefix, suffix or stutter closure)
of a trace set. -/

/-! ## Reply transport along name maps -/

/-- Carry a reply across a name map. Name maps do not change the reply type,
    so this is the identity on each constructor; it is needed because
    `(o.mapName f).Resp` does not reduce to `o.Resp` for a variable `o`. -/
def Op.respMapName {N N' : Type} (f : N → N') : (o : Op N) → o.Resp → (o.mapName f).Resp
  | .read .., r => r
  | .write .., r => r
  | .fileSize .., r => r

/-- Carry a reply of a renamed operation back to the original operation. -/
def Op.respUnmapName {N N' : Type} (f : N → N') : (o : Op N) → (o.mapName f).Resp → o.Resp
  | .read .., r => r
  | .write .., r => r
  | .fileSize .., r => r

/-- Move an operation into the subtype of names satisfying `p`, given a proof
    that its name does. -/
def Op.toSubtype {N : Type} (p : N → Prop) : (o : Op N) → p o.vfsName → Op (Subtype p)
  | .read n pa off cnt, h => .read ⟨n, h⟩ pa off cnt
  | .write n pa off d, h => .write ⟨n, h⟩ pa off d
  | .fileSize n pa, h => .fileSize ⟨n, h⟩ pa

/-- Carry a reply to the subtype operation (identity on each constructor). -/
def Op.respToSubtype {N : Type} (p : N → Prop) :
    (o : Op N) → (h : p o.vfsName) → o.Resp → (o.toSubtype p h).Resp
  | .read .., _, r => r
  | .write .., _, r => r
  | .fileSize .., _, r => r

/-! ## Events and traces -/

/-- One observed VFS step: an operation and the typed reply it received. -/
structure Event (N : Type) where
  op : Op N
  response : op.Resp

/-- A finite trace of VFS events, oldest first. The monoid is list append. -/
abbrev Trace (N : Type) := List (Event N)

/-- A set of finite traces (a trace language), ordered by inclusion. -/
abbrev TraceSet (N : Type) := Set (Trace N)

namespace Event

variable {N N' : Type}

/-- The VFS name an event touches. -/
def vfsName (e : Event N) : N := e.op.vfsName

/-- The path an event touches. -/
def path (e : Event N) : String := e.op.path

/-- Rename the VFS name of an event, keeping the exact reply. -/
def mapName (f : N → N') (e : Event N) : Event N' :=
  ⟨e.op.mapName f, e.op.respMapName f e.response⟩

/-- Move an event into the subtype of names satisfying `p`, given a proof. -/
def toSubtype (p : N → Prop) (e : Event N) (h : p e.vfsName) : Event (Subtype p) :=
  ⟨e.op.toSubtype p h, e.op.respToSubtype p h e.response⟩

/-- Move an event into the subtype of names satisfying `p` if its name does. -/
def toSubtype? (p : N → Prop) [DecidablePred p] (e : Event N) : Option (Event (Subtype p)) :=
  if h : p e.vfsName then some (e.toSubtype p h) else none

end Event

namespace Trace

variable {N N' : Type}

/-- Rename every event of a trace. -/
def mapName (f : N → N') (t : Trace N) : Trace N' := t.map (Event.mapName f)

/-- Keep the events whose VFS name passes a Boolean test, in order. -/
def filterBy (b : N → Bool) (t : Trace N) : Trace N := t.filter (fun e => b e.vfsName)

/-- Keep the events whose VFS name satisfies a decidable predicate, in order.
    For a set of names `S`, use `t.restrict (· ∈ S)`. -/
def restrict (p : N → Prop) [DecidablePred p] (t : Trace N) : Trace N :=
  t.filterBy (fun n => decide (p n))

/-- Keep the events whose VFS name satisfies `p`, moved into the subtype
    `Subtype p`. Re-embedding along `Subtype.val` gives `t.restrict p`. -/
def toSubtype (p : N → Prop) [DecidablePred p] (t : Trace N) : Trace (Subtype p) :=
  t.filterMap (Event.toSubtype? p)

/-- Name transport as a monoid homomorphism of free monoids. -/
def mapNameHom (f : N → N') : FreeMonoid (Event N) →* FreeMonoid (Event N') :=
  FreeMonoid.map (Event.mapName f)

end Trace

namespace TraceSet

variable {N N' : Type}

/-- Direct image of a trace set along a name map. -/
def image (f : N → N') (L : TraceSet N) : TraceSet N' := Trace.mapName f '' L

/-- Inverse image of a trace set along a name map: the traces whose renaming
    lies in `M`. -/
def preimage (f : N → N') (M : TraceSet N') : TraceSet N := Trace.mapName f ⁻¹' M

/-- Direct image of a trace set under a Boolean name filter. -/
def filterBy (b : N → Bool) (L : TraceSet N) : TraceSet N := Trace.filterBy b '' L

/-- Direct image of a trace set under a predicate name filter. -/
def restrict (p : N → Prop) [DecidablePred p] (L : TraceSet N) : TraceSet N :=
  Trace.restrict p '' L

/-- Direct image of a trace set under restriction into the subtype. -/
def toSubtype (p : N → Prop) [DecidablePred p] (L : TraceSet N) : TraceSet (Subtype p) :=
  Trace.toSubtype p '' L

/-- The unit of concatenation: only the empty trace. -/
def unit : TraceSet N := {[]}

/-- Concatenation: every trace of `L` followed by every trace of `M`. -/
def concat (L M : TraceSet N) : TraceSet N := Set.image2 (· ++ ·) L M

/-- Trace sets are Mathlib languages over the event alphabet. -/
def toLanguage : TraceSet N ≃ Language (Event N) := Equiv.refl _

end TraceSet

end Silmaril.Machine.SQLite.Spec.Vfs
