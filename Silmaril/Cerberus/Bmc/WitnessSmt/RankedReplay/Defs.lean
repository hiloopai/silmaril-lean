module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Core Core.Dynamics Core.MemoryTrace.IntSlot Mem.Concrete

/-- Ranks identify occurrences, even when two occurrences have identical
operands. Rank zero is the specified write entering the replay footprint,
not a Raw operation to replay. -/
structure Carrier (n : Nat) where
  initial : Int
  fits : IntRange initial
  ordinary : Fin n → Op

variable {n : Nat}

abbrev Rank (n : Nat) := Fin (n+1)

def Carrier.op (c : Carrier n) : Rank n → Op := Fin.cases (.write c.initial c.fits) c.ordinary

def formOf : Op → ConcreteRC11.Form
  | .read => .load .na
  | .write .. => .store .na

def kindOf : Op → BaseWitness.Kind
  | .read => .load
  | .write .. => .store

def Carrier.payload (c : Carrier n) (i : Rank n) : Int := (c.op i).next c.initial

def Carrier.rows (x : Fixed (n+1)) : List (Rank n) :=
  (List.finRange (n+1)).filter (fun i => i != 0 && x.active i)

def Carrier.prefix (x : Fixed (n+1)) (r : Rank n) : List (Rank n) :=
  (Carrier.rows x).filter (fun i => decide (i < r))

def Carrier.ops (c : Carrier n) (x : Fixed (n+1)) := (Carrier.rows x).map c.op

def Carrier.source (c : Carrier n) (rows : List (Rank n)) : Rank n :=
  rows.foldl (fun s i => if (kindOf (c.op i)).isWrite then i else s) 0

/-- Interpret the base-witness value facts on the same ranked operands.
This links the tested equality to specified scalar values, not to the
expected replay result. No facts about inactive value coordinates are needed. -/
structure Linked (c : Carrier n) (x : Fixed (n+1)) where
  readValue : Rank n → Int
  writeValue : Rank n → Int
  initialActive : x.active 0 = true
  initialRank : ∀ i, x.initial i = (i == 0)
  form : ∀ i, (x.event i).form = formOf (c.op i)
  ordinaryOrder : ∀ {i j}, i ≠ 0 → x.active i = true → x.active j = true → i < j →
    x.structural .po i j = true
  oneSlot : ∀ i j, x.active i = true → x.active j = true → (x.kind i).isWrite = true →
    (x.kind j).isWrite = true → x.sameLoc i j = true
  specifiedRead : ∀ {r}, x.active r = true → (x.kind r).isRead = true → x.value.readSpecified r = true
  writeOperand : ∀ {s}, x.active s = true → (x.kind s).isWrite = true →
    x.value.wholeWriteUnspecified s = false ∧ writeValue s = c.payload s
  scalarIndex : ∀ {r s}, x.active r = true → x.active s = true → (x.kind r).isRead = true →
    (x.kind s).isWrite = true → x.value.indexedWriteUnspecified r s = false
  valueOperand : ∀ {r s}, x.active r = true → x.active s = true → (x.kind r).isRead = true →
    (x.kind s).isWrite = true → x.value.readEqIndexed r s = decide (readValue r = writeValue s)

theorem Linked.role {c : Carrier n} {x : Fixed (n+1)} (l : Linked c x) (i : Rank n) :
    x.kind i = kindOf (c.op i) := by
  unfold Fixed.kind
  rw [l.form]
  cases c.op i <;> rfl

def Linked.reads {c : Carrier n} {x : Fixed (n+1)} (l : Linked c x) : List (Rank n × Int) :=
  ((Carrier.rows x).filter (fun i => (kindOf (c.op i)).isRead)).map (fun i => (i,l.readValue i))

/-- The Raw segment for a rank is supplied at that rank, before erasing the
tags to `IntSlot.Plan`. The checked active projection supplies the list. -/
inductive SegmentPlan (c : Carrier n) (file : Program) (labels : Labels) (id addr : Int) :
    Cursor → List (Rank n) → Cursor → Prop where
  | nil (a : Cursor) : SegmentPlan c file labels id addr a [] a
  | cons {a b d : Cursor} {i : Rank n} {is : List (Rank n)} :
    Segment file labels id addr (c.op i) a b → SegmentPlan c file labels id addr b is d →
    SegmentPlan c file labels id addr a (i :: is) d

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay
