module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics Core.MemoryTrace.IntSlot Guard
open Silmaril.Compile.Core.Verified.ConvInt

variable {p : TypedProfile.FileProjection}

def Selected.context (q : Selected p) : ReaderContext := ⟨p,q.suffix⟩

/-- Use the very right child checked by the parent scan, not a new erasure
or an alleged standalone procedure declaration. -/
def Selected.erasedSuffix (q : Selected p) : Erased q.context :=
  ⟨q.node.rawRight,(congrArg (erase 128) q.suffixSource).trans q.node.rightErased,
    q.node.rightRawSites.trans ((congrArg (sites 128 []) q.suffixSource).trans q.node.rightSites).symm⟩

structure CheckedReader {c : ReaderContext} (e : Erased c) where
  guard : SelectedPrefix e
  yes : CheckedArm guard true
  no : CheckedArm guard false
  ret : SelectedReturn guard
  comparisonFits : IsInt c.reader.compare
  yesFits : IsInt yes.arm.literal
  noFits : IsInt no.arm.literal

def fitsInt (n : Int) : Decidable (IsInt n) := by unfold IsInt; infer_instance

structure CheckedSuffix (q : Selected p) where
  guard : SelectedPrefix q.erasedSuffix
  yes : CheckedArm guard true
  no : CheckedArm guard false
  ret : SelectedReturn guard
  comparisonFits : IsInt q.suffix.compare
  yesFits : IsInt yes.arm.literal
  noFits : IsInt no.arm.literal

def checkReader {c : ReaderContext} (e : Erased c) : Option (CheckedReader e) := do
  let guard ← selectPrefix e
  let yes ← selectArm guard true
  let no ← selectArm guard false
  let ret ← selectReturn guard
  letI := fitsInt c.reader.compare
  letI := fitsInt yes.arm.literal
  letI := fitsInt no.arm.literal
  if h : IsInt c.reader.compare ∧ IsInt yes.arm.literal ∧ IsInt no.arm.literal then
    some ⟨guard,yes,no,ret,h.1,h.2.1,h.2.2⟩
  else none

def checkSuffix (q : Selected p) : Option (CheckedSuffix q) := do
  let s ← checkReader q.erasedSuffix
  pure ⟨s.guard,s.yes,s.no,s.ret,s.comparisonFits,s.yesFits,s.noFits⟩

def CheckedReader.armsFor {c : ReaderContext} {e : Erased c} (s : CheckedReader e) : (b : Bool) → CheckedArm s.guard b
  | true => s.yes
  | false => s.no

def CheckedSuffix.arms {q : Selected p} (s : CheckedSuffix q) : (b : Bool) → CheckedArm s.guard b
  | true => s.yes
  | false => s.no

def Selected.taken (q : Selected p) : Bool := q.value == q.suffix.compare

def Selected.resultValue (q : Selected p) : Int := (if q.taken then q.suffix.yes else q.suffix.no).literal

def slotEnv (p : TypedProfile.FileProjection) (base : Env) (id addr : Int) : Env :=
  extendEnv [(p.global.name,.object (.pointer (.allocated id addr)))] base

def returnReady (value : Int) (m : Mem.Concrete.State) : State := ⟨.value (specified value),[],m⟩

/-- The selected literal at the value actually reaching the reader. -/
def readerResult (r : Reader) (old : Int) : Int := (if old == r.compare then r.yes else r.no).literal

/-- The reader's three actual links, before any attribution to ranked sites.
The stores' range and both post-store footprints use the selected literal. -/
structure TerminalLinks {c : ReaderContext} {e : Erased c} (s : CheckedReader e)
    (file : Program) (labels : Labels) (base : Env) (id addr old : Int) (m final : Mem.Concrete.State) : Prop where
  links : ∃ atArm atReturn, ∃ fits : IsInt (readerResult c.reader old),
    let result := readerResult c.reader old
    LinkedStep file labels id addr .read old (e.entry base m id addr) (s.guard.armEntry base atArm id addr old) ∧
    Mem.Concrete.InitializedInt.Holds atArm id addr old ∧
    LinkedStep file labels id addr (.write result fits) old (s.guard.armEntry base atArm id addr old)
      (s.guard.afterArm base atReturn id addr old) ∧
    Mem.Concrete.InitializedInt.Holds atReturn id addr result ∧
    LinkedStep file labels id addr .read result (s.guard.afterArm base atReturn id addr old) (returnReady result final) ∧
    Mem.Concrete.InitializedInt.Holds final id addr result

/-- The actual links before erasure or attribution to ranked sites. -/
structure ReaderLinks {q : Selected p} (s : CheckedSuffix q) (file : Program) (labels : Labels) (base : Env)
    (id addr old : Int) (m final : Mem.Concrete.State) : Prop where
  links : ∃ mid atArm atReturn, ∃ prefixFits : IsInt q.value, ∃ armFits : IsInt q.resultValue,
    let env := slotEnv p base id addr
    LinkedStep file labels id addr (.write q.value prefixFits) old (q.entry env m) (q.suffixEntry env mid) ∧
    Mem.Concrete.InitializedInt.Holds mid id addr q.value ∧
    LinkedStep file labels id addr .read q.value (q.erasedSuffix.entry base mid id addr)
      (s.guard.armEntry base atArm id addr q.value) ∧
    Mem.Concrete.InitializedInt.Holds atArm id addr q.value ∧
    LinkedStep file labels id addr (.write q.resultValue armFits) q.value
      (s.guard.armEntry base atArm id addr q.value) (s.guard.afterArm base atReturn id addr q.value) ∧
    Mem.Concrete.InitializedInt.Holds atReturn id addr q.resultValue ∧
    LinkedStep file labels id addr .read q.resultValue (s.guard.afterArm base atReturn id addr q.value)
      (returnReady q.resultValue final) ∧ Mem.Concrete.InitializedInt.Holds final id addr q.resultValue

/-- A single Raw execution, with the actual replay observations and final
converted response. This is independent of ranked CAT/SMT for the new cut. -/
structure Completed (q : Selected p) (file : Program) (labels : Labels) (base : Env)
    (id addr old : Int) (m final : Mem.Concrete.State) : Prop where
  replay : ∃ prefixFits : IsInt q.value, ∃ armFits : IsInt q.resultValue,
    RoutedReplay file labels id addr (q.entry (slotEnv p base id addr) m) old
      [.write q.value prefixFits,.read,.write q.resultValue armFits,.read] [q.value,q.resultValue]
      ⟨.value (specified q.resultValue),[],final⟩ q.resultValue
  run : MemoryTrace.Run file labels (q.entry (slotEnv p base id addr) m)
    ["Store","Load","Store","Load"] (definedReturn q.resultValue final)
  slot : Mem.Concrete.InitializedInt.Holds final id addr q.resultValue

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed
