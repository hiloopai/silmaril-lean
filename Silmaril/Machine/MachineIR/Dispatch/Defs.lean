module

public import Silmaril.Machine.SQLiteInt.Defs
public import Silmaril.Machine.SQLiteSIMD.Defs
public import Silmaril.Machine.SQLiteFP.Defs

/-! Combined symbolic translation for the pinned SQLite instruction profile.
The successful result carries an executable summary in the selected lane. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Dispatch

inductive Summary where
  | bir (block : X86.Bir9.Block)
  | integer (plan : SQLiteInt.Summary)
  | simd (plan : SQLiteSIMD.Summary)
  | scalar (plan : SQLiteFP.Summary)

def Summary.eval : Summary → State → Result
  | .bir b => (Op.bir b).eval
  | .integer p => p.eval
  | .simd p => p.eval
  | .scalar p => p.eval

/-- Preserve existing BIR, then try the three complementary translations.
Only translation failure can try another lane. A runtime stop is terminal. -/
def summarize : Op → Option Summary
  | .bir b => some (.bir b)
  | op =>
    match SQLiteInt.summarize op with
    | some p => some (.integer p)
    | none =>
      match SQLiteSIMD.summarize op with
      | some p => some (.simd p)
      | none => (SQLiteFP.summarize? op).map .scalar

/-- Strict symbolic translation. A missing summary is explicit. -/
def fromBytes (bytes : List X86.Byte) : Option Summary :=
  (compile bytes).bind summarize

/-- In mixed execution a declined translation retains the original
typed operation. Byte and scope validation still precede dispatch. -/
def backend : Rewrite.Backend := fun op => (summarize op).map Summary.eval

def step (t : Table) := Rewrite.step [backend] t

end Silmaril.Machine.MachineIR.Dispatch
