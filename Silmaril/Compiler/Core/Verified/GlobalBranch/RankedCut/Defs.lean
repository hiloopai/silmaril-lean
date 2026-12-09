module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Comparison.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut

open Core Core.Dynamics Skeleton WitnessSmt WitnessSmt.RankedReplay
open Core.MemoryTrace.IntSlot Mem.Concrete

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}

/-- Drop the allocation row. The initializer store becomes the incoming
specified value; all four reader sites retain their positions. -/
def sourceRow (i : Rank 4) : Fin Branch.Rows := i.succ

def site (p : Prepared c file seed base) (i : Rank 4) : Branch.PathRoot × Branch.Site :=
  ([ (.initializer, ⟨p.storeId, Stage.path .store⟩),
     (.reader, p.shape.body.guard), (.reader, p.shape.body.yes),
     (.reader, p.shape.body.no), (.reader, p.shape.body.result) ] : List _).get i

def path (p : Prepared c file seed base) (i : Rank 4) : Branch.PathRoot × CoreAdapter.Path :=
  ((site p i).1, (site p i).2.path)

def carrier (p : Prepared c file seed base) (yes : IntRange c.reader.yes.literal)
    (no : IntRange c.reader.no.literal) : Carrier 4 :=
  ⟨p.old, p.slot.initialized.bounded, fun i =>
    ([.read, .write c.reader.yes.literal yes, .write c.reader.no.literal no, .read] : List Op).get i⟩

def sourceFixed (p : Prepared c file seed base) (thread : Nat) : Fixed Branch.Rows :=
  p.shape.fixed thread p.readValues

def readValue (p : Prepared c file seed base) (i : Rank 4) : Int :=
  if sourceRow i = Branch.ReadSite.guard.index then p.readValues.guard
  else if sourceRow i = Branch.ReadSite.result.index then p.readValues.result else 0

/-- Keep the prepared source read operands separate from computed replay
values so that read agreement is a theorem, not a definition. -/
def fixed (p : Prepared c file seed base) (d : Carrier 4) (thread : Nat) : Fixed 5 :=
  let x := synthesize d (fun i => (sourceFixed p thread).active (sourceRow i)) thread
  { x with value := { x.value with readEqIndexed := fun r s => decide (readValue p r = d.payload s) } }

variable {u : Upstream} {es : List Emission} {p : Prepared c file seed base}

def opOrigin : Op → Origin
  | .read => .load
  | .write .. => .store

def occurrence (p : Prepared c file seed base) (k : p.Skeleton u es) (d : Carrier 4) (i : Rank 4) : Bool :=
  k.bindings.any fun b => typedPath b == path p i && b.2.aid == (site p i).2.id &&
    b.2.identity.origin == opOrigin (d.op i)

def primitive (p : Prepared c file seed base) (d : Carrier 4) (thread : Nat) (i : Rank 4) : Bool :=
  let x := sourceFixed p thread
  decide ((x.event (sourceRow i)).form = formOf (d.op i)) &&
    (match d.op i with
     | .read => true
     | .write z _ => p.shape.storePayload (sourceRow i) == some z) &&
    (x.event (sourceRow i)).thread == .ordinary thread

/-- Compare the ordinary active restriction only. Old store-to-reader `po`
is not used as an outgoing `po` edge from rank zero. -/
def relations (p : Prepared c file seed base) (d : Carrier 4) (thread : Nat) (a b : Rank 4) : Bool :=
  let x := sourceFixed p thread
  let y := fixed p d thread
  (x.sameLoc (sourceRow a) (sourceRow b) == y.sameLoc a b) &&
  (!y.active a || !y.active b || a == 0 || b == 0 ||
    (x.structural .po (sourceRow a) (sourceRow b) == y.structural .po a b))

/-- A checked projection, not a transport of RF selectors, clocks or a
captured model. The certificate retains identities even for inactive sites. -/
structure Checked (p : Prepared c file seed base) (k : p.Skeleton u es) (thread : Nat) : Type where
  yes : IntRange c.reader.yes.literal
  no : IntRange c.reader.no.literal
  occurrences : (List.finRange 5).all (occurrence p k (carrier p yes no)) = true
  primitives : (List.finRange 5).all (primitive p (carrier p yes no) thread) = true
  orderAndSlot : (List.finRange 5).all (fun a => (List.finRange 5).all
    (relations p (carrier p yes no) thread a)) = true

def Checked.operations {k : p.Skeleton u es} {t : Nat} (q : Checked p k t) : Carrier 4 := carrier p q.yes q.no

local instance (z : Int) : Decidable (IntRange z) := inferInstanceAs (Decidable (_ ∧ _))

def check (p : Prepared c file seed base) (k : p.Skeleton u es) (thread : Nat) : Option (Checked p k thread) := do
  if yes : IntRange c.reader.yes.literal then
    if no : IntRange c.reader.no.literal then
      let d := carrier p yes no
      if h : (List.finRange 5).all (occurrence p k d) = true ∧
          (List.finRange 5).all (primitive p d thread) = true ∧
          (List.finRange 5).all (fun a => (List.finRange 5).all (relations p d thread a)) = true then
        some ⟨yes,no,h.1,h.2.1,h.2.2⟩
      else none
    else none
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut
