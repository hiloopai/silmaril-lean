module

public import Silmaril.Dwarf.Bindings.Transfer.Defs
public import Silmaril.Dwarf.Bindings.Slice.Defs

/-! # DWARF 5 §3.4.2 call-site data at the instant of transfer -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings.CallData

/-- Independent allocation and contents of one contiguous scalar pointee. -/
structure Pointee where
  address : Nat
  bytes : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- Keyed by concrete call-site parameter. An error denotes unknown evidence. -/
abbrev Evidence := DieId → Result (Option Pointee)

abbrev Unclaimed (t : Info.Target) : Prop :=
  t.die.attribute 0x85 = none ∧ t.die.attribute 0x86 = none

/-- No extra dereference for a computed address or value. -/
def compareExpression (s : Transfer.Snapshot) (t : Info.Target) (name value : Nat) :
    Transfer.Checked Unit := do
  let some a := t.die.attribute name | return ()
  let v ← Transfer.scalar s t a
  if v = value then return () else throw (.binding .mismatch)

/-- This profile compares the plain passed pointer to the reference address.
When location is omitted, the passed object address supplies the location. -/
def check (s : Transfer.Snapshot) (t : Info.Target) (arg : Transfer.Argument)
    (fact : Result (Option Pointee)) : Transfer.Checked Unit := do
  let e ← fact.mapError CheckError.binding
  match e with
  | none =>
    if Unclaimed t then return () else throw (.binding .incomplete)
  | some obj =>
    if Unclaimed t then throw (.binding .unavailable)
    if obj.bytes = 0 ∨ obj.bytes > s.machine.size.bytes then throw (.binding .unsupported)
    if arg.expected.bits ≠ s.machine.size.bits then throw (.binding .conflict)
    if obj.address ≠ arg.expected.value then throw (.binding .mismatch)
    compareExpression s t 0x85 obj.address
    compareExpression s t 0x86 obj.value
    let v ← (s.machine.load obj.address obj.bytes).mapError CheckError.machine
    if v = obj.value then return () else throw (.binding .mismatch)

/-- Every present attribute agrees, and the complete bytes agree independently. -/
def DataTrue (s : Transfer.Snapshot) (t : Info.Target) (arg : Transfer.Argument)
    (fact : Result (Option Pointee)) : Prop :=
  (fact = .ok none ∧ Unclaimed t) ∨
  ∃ obj, fact = .ok (some obj) ∧ ¬ Unclaimed t ∧
    0 < obj.bytes ∧ obj.bytes ≤ s.machine.size.bytes ∧
    arg.expected.bits = s.machine.size.bits ∧ obj.address = arg.expected.value ∧
    (∀ a, t.die.attribute 0x85 = some a → Transfer.ScalarTrue s t a obj.address) ∧
    (∀ a, t.die.attribute 0x86 = some a → Transfer.ScalarTrue s t a obj.value) ∧
    s.machine.load obj.address obj.bytes = .ok obj.value

def arguments (s : Transfer.Snapshot) (facts : Evidence) (site : CallSite) :
    List Info.Target → List Transfer.Argument → Transfer.Checked Unit
  | [], [] => .ok ()
  | t :: ts, a :: args => do
    Transfer.checkPassed s site t a
    check s t a (facts a.die)
    arguments s facts site ts args
  | _, _ => .error (.binding .incomplete)

/-- A complete physical function slice supplies the call candidates. -/
def validate (s : Transfer.Snapshot) (profile : Info.Profile) (pin : Info.Target)
    (key : CallKey) (truth : Result Transfer.Event) (facts : Evidence) :
    Transfer.Checked Unit := do
  let rows ← (Slice.collect s.cat profile s.sections.tables pin).mapError CheckError.binding
  Transfer.validateUsing (arguments s facts) s (.ok rows.calls) key truth

/-- The ordered physical arguments and data obligations refer to the same children. -/
def Correct (s : Transfer.Snapshot) (profile : Info.Profile) (pin : Info.Target)
    (key : CallKey) (truth : Result Transfer.Event) (facts : Evidence) : Prop :=
  ∃ xs event site t, Slice.Complete s.cat profile s.sections.tables pin xs ∧
    truth = .ok event ∧ Unique xs.calls (fun c => key.matches c = true) site ∧
    Transfer.Matches s site event ∧
    Info.AtDestination s.cat (.info site.die.object site.die.offset) t ∧
    t.owner.header.addressSize = s.machine.size.bytes ∧
    Transfer.CalleeTrue s t site.origin event.callee ∧
    Transfer.ArgumentsTrue s site (Transfer.children t) event.args ∧
    ∀ pair ∈ (Transfer.children t).zip event.args, DataTrue s pair.1 pair.2 (facts pair.2.die)

end Silmaril.Dwarf.Bindings.CallData
end
