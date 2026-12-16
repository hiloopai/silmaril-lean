module

public import Silmaril.Dwarf.Bindings.Sections.Defs

/-! # DWARF 5 §3.4.1–2 at a pre-transfer machine snapshot -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings
namespace Transfer

abbrev Checked := Except CheckError

/-- A direct identity or a computed target address with an optional pointer object. -/
inductive Callee where
  | direct (id : DieId)
  | indirect (pointer : Option DieId) (address : Nat)
  deriving DecidableEq, Repr

/-- The reference layout must identify physical storage for each argument. -/
structure Argument where
  die : DieId
  formal : Option DieId
  expected : Location.Expected
  deriving DecidableEq, Repr

/-- Obtain these facts from a single dynamic transfer and an independent identity map. -/
structure Event where
  site : DieId
  pc : Nat
  returnPc : Option Nat
  frames : List Entity
  tailCall : Bool
  callee : Callee
  args : List Argument
  deriving DecidableEq, Repr

structure Snapshot where
  cat : Info.Catalog
  sections : SectionInputs
  machine : Location.Machine
  frameBase : Option Nat := none
  /-- Opt in to producers that encode a target as a register location. -/
  registerTargets : Bool := false

abbrev RegisterTarget (s : Snapshot) (a : Info.Attribute) : Prop :=
  s.registerTargets = true ∧ (a.name = 0x83 ∨ a.name = 0x84)

/-- Evaluate the final generic stack term itself. Only explicit dereferences load memory. -/
def scalar (s : Snapshot) (t : Info.Target) (a : Info.Attribute) : Checked Nat := do
  unless a.form = 0x18 do throw (.binding .unsupported)
  let .octets bs := a.value | throw (.binding .invalid)
  let ctx ← (s.sections.context t.owner).mapError CheckError.binding
  let d ← (Location.decodeExpression ctx bs).mapError
    (fun err => CheckError.binding (SectionInputs.problem err))
  match d with
  | .whole (.memory e) => (e.eval s.machine s.frameBase).mapError CheckError.machine
  | .whole (.register r) =>
    if RegisterTarget s a then (s.machine.register r).mapError CheckError.machine
    else .error (.binding .unsupported)
  | .whole .absent => throw (.binding .incomplete)
  | _ => throw (.binding .unsupported)

def ScalarTrue (s : Snapshot) (t : Info.Target) (a : Info.Attribute) (v : Nat) : Prop :=
  ∃ bs ctx, a.form = 0x18 ∧ a.value = .octets bs ∧
    s.sections.context t.owner = .ok ctx ∧
    ((∃ e, Location.decodeExpression ctx bs = .ok (.whole (.memory e)) ∧
      e.eval s.machine s.frameBase = .ok v) ∨
     (RegisterTarget s a ∧ ∃ r, Location.decodeExpression ctx bs = .ok (.whole (.register r)) ∧
      s.machine.register r = .ok v))

/-- Ordinary and clobbered expressions are mutually exclusive. Both are checked at the call. -/
def targetAttribute (t : Info.Target) : Result Info.Attribute :=
  match t.die.attribute 0x83, t.die.attribute 0x84 with
  | some a, none | none, some a => .ok a
  | some _, some _ => .error .conflict
  | none, none => .error .unavailable

def pointer : CallOrigin → Option DieId
  | .indirect p => some p
  | _ => none

def recoverCallee (s : Snapshot) (t : Info.Target) (origin : CallOrigin) : Checked Callee :=
  match origin with
  | .direct id =>
    if t.die.attribute 0x83 = none ∧ t.die.attribute 0x84 = none then .ok (.direct id)
    else .error (.binding .conflict)
  | _ => do
    let a ← (targetAttribute t).mapError CheckError.binding
    let addr ← scalar s t a
    if addr ≥ s.machine.size.modulus then throw (.binding .conflict)
    return .indirect (pointer origin) addr

/-- No address-to-subprogram inference for indirect calls. -/
def CalleeTrue (s : Snapshot) (t : Info.Target) (origin : CallOrigin) : Callee → Prop
  | .direct id => origin = .direct id ∧
    t.die.attribute 0x83 = none ∧ t.die.attribute 0x84 = none
  | .indirect p addr =>
    (origin = .missing ∨ ∃ id, origin = .indirect id) ∧ p = pointer origin ∧
    addr < s.machine.size.modulus ∧ ∃ a,
      ((t.die.attribute 0x83 = some a ∧ t.die.attribute 0x84 = none) ∨
       (t.die.attribute 0x83 = none ∧ t.die.attribute 0x84 = some a)) ∧ ScalarTrue s t a addr

/-- Resolve the optional reference without substituting an argument position. -/
def formal (cat : Info.Catalog) (t : Info.Target) : Result (Option DieId) := do
  let some a := t.die.attribute 0x80 | return none
  let some r := a.reference? | throw .invalid
  let f ← (cat.resolve t.owner.header.id r).mapError Projection.problem
  if f.owner.header.id.space ≠ .info then throw .unsupported
  if f.die.tag ≠ 0x05 then throw .invalid
  let id := Projection.identity f
  let _ ← Projection.target cat id
  return some id

def physical (slice : Location.Slice) : Bool :=
  match slice.place with
  | .register _ | .memory _ => true
  | _ => false

/-- Scope of the caller while transferring control. -/
def scope (site : CallSite) : List Location.Span :=
  site.owner.code.map fun r => ⟨r.lo, r.hi⟩

def checkValue (s : Snapshot) (t : Info.Target) (v : Nat) : Checked Unit := do
  let some a := t.die.attribute 0x7e | return ()
  let actual ← scalar s t a
  if actual = v then return () else throw (.binding .mismatch)

/-- Compare an argument's actual storage and any computed value at the same instant. -/
def checkPassed (s : Snapshot) (site : CallSite) (t : Info.Target)
    (arg : Argument) : Checked Unit := do
  unless t.die.tag = 0x49 do throw (.binding .unsupported)
  let _ ← (Projection.target s.cat (Projection.identity t)).mapError CheckError.binding
  let f ← (formal s.cat t).mapError CheckError.binding
  unless arg.die = Projection.identity t ∧ arg.formal = f do throw (.binding .mismatch)
  let some layout := arg.expected.layout | throw (.binding .incomplete)
  unless layout.all physical do throw (.binding .unsupported)
  let some a := t.die.attribute 2 | throw (.binding .incomplete)
  let ls ← (s.sections.storage t a).mapError CheckError.binding
  let ok ← (Location.verifyAtPC (scope site) ls s.machine s.frameBase arg.expected).mapError
    CheckError.machine
  unless ok do throw (.binding (comparisonProblem ls s.machine.pc))
  checkValue s t arg.expected.value

/-- Strict by-value profile. The CallData profile also checks pointee claims. -/
def checkArgument (s : Snapshot) (site : CallSite) (t : Info.Target)
    (arg : Argument) : Checked Unit :=
  if (t.die.attribute 0x85).isSome ∨ (t.die.attribute 0x86).isSome then
    .error (.binding .unsupported)
  else checkPassed s site t arg

def ArgumentTrue (s : Snapshot) (site : CallSite) (t : Info.Target) (arg : Argument) : Prop :=
  t.die.tag = 0x49 ∧ arg.die = Projection.identity t ∧ formal s.cat t = .ok arg.formal ∧
  (∀ v, t.die.attribute 0x7e = some v → ScalarTrue s t v arg.expected.value) ∧
  ∃ layout a ls, arg.expected.layout = some layout ∧ layout.all physical = true ∧
    t.die.attribute 2 = some a ∧ s.sections.storage t a = .ok ls ∧
    Location.AtPCTrue (scope site) ls s.machine s.frameBase arg.expected

/-- Keep every immediate child of the concrete call in producer order. -/
def children (t : Info.Target) : List Info.Target :=
  (t.owner.entries.filter (fun d => d.parent == some t.die.pos)).map (fun d => ⟨t.owner, d⟩)

def checkArguments (s : Snapshot) (site : CallSite) :
    List Info.Target → List Argument → Checked Unit
  | [], [] => .ok ()
  | t :: ts, arg :: args => do
    checkArgument s site t arg
    checkArguments s site ts args
  | _, _ => .error (.binding .incomplete)

inductive ArgumentsTrue (s : Snapshot) (site : CallSite) : List Info.Target → List Argument → Prop
  | nil : ArgumentsTrue s site [] []
  | cons {t ts a args} : ArgumentTrue s site t a → ArgumentsTrue s site ts args →
      ArgumentsTrue s site (t :: ts) (a :: args)

/-- All recorded PCs must agree. A return-only record still needs a live instruction PC. -/
abbrev Matches (s : Snapshot) (site : CallSite) (event : Event) : Prop :=
  s.machine.pc = event.pc ∧ event.pc < s.machine.size.modulus ∧ site.owner.Active event.pc ∧
  (site.callPc = none ∨ site.callPc = some event.pc) ∧
  (site.returnPc = none ∨ site.returnPc = event.returnPc) ∧
  site.die = event.site ∧ site.owner.frames = event.frames ∧ site.tailCall = event.tailCall

/-- Dispatch to the selected argument checker only after the unique site, recorded
addresses, pre-transfer snapshot and destination agree. -/
def validateUsing (check : CallSite → List Info.Target → List Argument → Checked Unit)
    (s : Snapshot) (rows : Result (List CallSite)) (key : CallKey)
    (truth : Result Event) : Checked Unit := do
  let event ← truth.mapError CheckError.binding
  let site ← (lookupCall rows key).mapError CheckError.binding
  if site.returnPc.isSome ∧ event.returnPc.isNone then throw (.binding .incomplete)
  unless Matches s site event do throw (.binding .mismatch)
  let t ← (Projection.target s.cat site.die).mapError CheckError.binding
  unless t.owner.header.addressSize = s.machine.size.bytes do throw (.binding .conflict)
  let callee ← recoverCallee s t site.origin
  unless callee = event.callee do throw (.binding .mismatch)
  check site (children t) event.args

/-- Check the transfer and all ordered arguments in the strict by-value profile. -/
def validate (s : Snapshot) (profile : Info.Profile) (ids : List DieId) (key : CallKey)
    (truth : Result Event) : Checked Unit :=
  validateUsing (checkArguments s) s (projectCalls s.cat profile s.sections.tables ids) key truth

/-- Per-event agreement, independent of argument traversal and candidate selection code. -/
def Correct (s : Snapshot) (profile : Info.Profile) (ids : List DieId) (key : CallKey)
    (truth : Result Event) : Prop :=
  (∀ u ∈ s.cat.units, u.WellFormed profile) ∧
  ∃ event rows site t, truth = .ok event ∧ rows.map CallSite.die = ids ∧ ValidCalls rows ∧
    (∀ c ∈ rows, Projection.DescribesCall s.cat s.sections.tables c.die c) ∧
    Unique rows (fun c => key.matches c = true) site ∧ Matches s site event ∧
    Info.AtDestination s.cat (.info site.die.object site.die.offset) t ∧
    t.owner.header.addressSize = s.machine.size.bytes ∧
    CalleeTrue s t site.origin event.callee ∧ ArgumentsTrue s site (children t) event.args

end Transfer
end Silmaril.Dwarf.Bindings
end
