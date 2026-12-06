module

public import Silmaril.Cerberus.Core.MemoryTrace.Defs
public import Silmaril.Cerberus.Mem.InitializedInt.Defs

@[expose] public section

namespace Silmaril.Cerberus.Core.MemoryTrace.IntSlot

open Dynamics Mem.Concrete

/-- A linked memory operand. Both Raw actions use this allocated pointer and
registered signed-int type; a write carries the checked specified value. -/
inductive Op where
  | read
  | write (value : Int) (fits : IntRange value)

def Op.label : Op → String
  | .read => "Load"
  | .write .. => "Store"

def Op.next (old : Int) : Op → Int
  | .read => old
  | .write z _ => z

def Op.observe (old : Int) : Op → List Int
  | .read => [old]
  | .write .. => []

/-- The plan consists only of active occurrences in their chosen order. -/
def readValues (old : Int) : List Op → List Int
  | [] => []
  | op :: rest => op.observe old ++ readValues (op.next old) rest

def finalValue (old : Int) (ops : List Op) : Int := ops.foldl Op.next old

/-- The last active store in a prefix; `none` leaves the initialized value. -/
def latestWrite : List Op → Option Int
  | [] => none
  | .read :: rest => latestWrite rest
  | .write z _ :: rest => (latestWrite rest).orElse (fun _ => some z)

structure Cursor where
  control : Control
  stack : List Frame

def Cursor.at (c : Cursor) (m : Mem.Concrete.State) : Dynamics.State := ⟨c.control,c.stack,m⟩

def Op.ready (op : Op) (id addr : Int) (ann : List Annot) (k : List Frame) : Cursor :=
  let ty : Val := .ctype (intType ann)
  let ptr : Val := .object (.pointer (.allocated id addr))
  match op with
  | .read => ⟨.apply (.memory .load) [ty,ptr], k⟩
  | .write z _ => ⟨.apply (.memory .store) [ty,ptr,.loaded (.specified (.integer z))], k⟩

def Op.returned (op : Op) (old addr : Int) (k : List Frame) : Cursor :=
  let token := k.findSome? (fun | .excluded n => some n | _ => none)
  match op with
  | .read => ⟨.value (.loaded (.specified (.integer old))), .annotations [⟨token,[],false,addr,4⟩] :: k⟩
  | .write .. => ⟨.value .unit, .annotations [⟨token,[],true,addr,4⟩] :: k⟩

variable (file : Program) (labels : Labels) (id addr : Int)

/-- Only the administrative fragment is assumed executable. It performs no
memory-labelled steps and preserves the particular slot (not all memory). -/
def Silent (entry exit : Cursor) (value : Int) : Prop :=
  ∀ m, InitializedInt.Holds m id addr value →
    ∃ m', Local file labels false (entry.at m) [] (exit.at m') ∧ InitializedInt.Preserved m m' id addr

/-- The per-occurrence linking premise: reach the actual typed primitive and
resume at the following cursor after its actual result. No memory operation
or observed read value is assumed here. -/
structure Segment (op : Op) (entry exit : Cursor) where
  ann : List Annot
  stack : List Frame
  enter : ∀ old, Silent file labels id addr entry (op.ready id addr ann stack) old
  leave : ∀ old, Silent file labels id addr (op.returned old addr stack) exit (op.next old)

inductive Plan : Cursor → List Op → Cursor → Prop where
  | nil (c : Cursor) : Plan c [] c
  | cons {a b c : Cursor} {op : Op} {ops : List Op} :
    Segment file labels id addr op a b → Plan b ops c → Plan a (op :: ops) c

/-- Evidence at every boundary and at the actual primitive. In a read node
`returned` retains the specified integer before the continuation consumes it. -/
inductive Replay : Dynamics.State → Int → List Op → List Int → Dynamics.State → Int → Prop where
  | nil {s : Dynamics.State} {old : Int} : InitializedInt.Holds s.memory id addr old → Replay s old [] [] s old
  | cons {s t u : Dynamics.State} {m₁ m₂ : Mem.Concrete.State} {op : Op} {ops : List Op}
      {obs : List Int} {old final : Int} {ann : List Annot} {k : List Frame} :
    InitializedInt.Holds s.memory id addr old → InitializedInt.Holds m₁ id addr old →
    Local file labels false s [] ((op.ready id addr ann k).at m₁) →
    Step file labels false ((op.ready id addr ann k).at m₁) (some op.label) ((op.returned old addr k).at m₂) →
    InitializedInt.Holds m₂ id addr (op.next old) →
    Local file labels false ((op.returned old addr k).at m₂) [] t →
    InitializedInt.Holds t.memory id addr (op.next old) →
    Replay t (op.next old) ops obs u final → Replay s old (op :: ops) (op.observe old ++ obs) u final

end Silmaril.Cerberus.Core.MemoryTrace.IntSlot
