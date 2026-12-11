module

public import Silmaril.Formats.Sqlite.Vdbe.Defs

/-! Run the read-only VDBE to its first ResultRow or Halt. A saved
continuation is the successor state paired with the fixed program/database. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Vdbe.Boundary

inductive Event where
  | row (values : List Value)
  | halt (code : Nat)
  deriving DecidableEq

def event (p : Program) (s : State) : Option Event :=
  match p[s.pc]? with
  | some (.resultRow first count) =>
    some (.row ((List.range count).map fun i => s.registers (first + i)))
  | some (.halt code) => some (.halt code)
  | _ => none

/-- The final instruction is included. Faults and infinite silent runs
have no such derivation. -/
inductive Next (db : Database) (p : Program) : State → Event → State → Prop where
  | emit {s t e} : step db p s = .ok t → event p s = some e → Next db p s e t
  | silent {s t u e} : step db p s = .ok t → event p s = none →
      Next db p t e u → Next db p s e u

variable {L N S : Type}

/-- A client may stop after any row. Halt ends the protocol. -/
inductive Walk (next : S → Event → S → Prop) : S → List Event → S → Prop where
  | nil (s) : Walk next s [] s
  | row {s t u vs es} : next s (.row vs) t → Walk next t es u → Walk next s (.row vs :: es) u
  | halt {s t code} : next s (.halt code) t → Walk next s [.halt code] t

def Edge (f : S → Option (Event × S)) (s : S) (e : Event) (t : S) : Prop :=
  f s = some (e, t)

/-- A local obligation for one machine and one edge of a shared specification.
Labels may include parameters and the graph may contain cycles. -/
def Implements (plan : L → Option (Event × L)) (inv : L → S → Prop)
    (next : S → Event → S → Prop) : Prop :=
  ∀ {l s e l'}, inv l s → Edge plan l e l' → ∃ t, next s e t ∧ inv l' t

structure Simulation (db : Database) (p : Program) (native : N → Option (Event × N))
    (plan : L → Option (Event × L)) (saved : L → N → Prop) (vdbe : L → State → Prop) : Prop where
  live : ∀ {l s}, vdbe l s → s.halted = none → (plan l).isSome
  machine : Implements plan saved (Edge native)
  abstractStep : Implements plan vdbe (Next db p)

def Related (saved : L → N → Prop) (vdbe : L → State → Prop) (n : N) (s : State) : Prop :=
  ∃ l, saved l n ∧ vdbe l s

/-- Both saved states satisfy their phase invariants with exactly this suffix left. -/
def jointPhase (left : L → N → Prop) (right : L → S → Prop)
    (l : L) (es : List Event) (x : N × S × List Event) : Prop :=
  left l x.1 ∧ right l x.2.1 ∧ x.2.2 = es

/-- Both walks consume the same ordered suffix and meet a joint endpoint condition. -/
def jointWalk (m : N → Event → N → Prop) (v : S → Event → S → Prop)
    (post : N → S → Prop) (x : N × S × List Event) : Prop :=
  ∃ d t, Walk m x.1 x.2.2 d ∧ Walk v x.2.1 x.2.2 t ∧ post d t

end Silmaril.Formats.Sqlite.Vdbe.Boundary
