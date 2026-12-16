module

public import Silmaril.Dwarf.Frame.Recovery.Defs

/-! # Decoded call frame programs (DWARF 4 and 5, §§6.4.1–6.4.3) -/

@[expose] public section

namespace Silmaril.Dwarf.Frame

/-- Normalized column edits. Offsets in edits have already been scaled to bytes. -/
inductive Edit where
  | cfa (rule : CfaRule)
  | cfaRegister (reg : Nat)
  | cfaOffset (bytes : Int)
  | column (reg : Nat) (rule : Rule)
  | nop
  deriving DecidableEq, Repr

inductive Instr where
  | edit (e : Edit)
  | advance (delta : Nat)
  | setLoc (pc : Nat)
  | restore (reg : Nat)
  | rememberState | restoreState
  deriving DecidableEq, Repr

/-- Resolved, flat, unaugmented CIE. The initial program is restricted to edits. -/
structure Cie where
  width : Width
  codeAlignment : Nat
  dataAlignment : Int
  returnReg : Nat
  initial : List Edit
  deriving DecidableEq, Repr

/-- An FDE with an already resolved CIE. The upper endpoint is exclusive. -/
structure Fde where
  cie : Cie
  start : Nat
  size : Nat
  program : List Instr
  deriving DecidableEq, Repr

def Fde.stop (f : Fde) : Nat := f.start + f.size

inductive ProgramError where
  | invalidRange
  | zeroAlignment
  | expectedBase
  | stackUnderflow
  | invalidLocation (current next : Nat)
  deriving DecidableEq, Repr

def Rules.set (s : Rules) (r : Nat) (rule : Rule) : Rules :=
  { s with reg := fun i => if i = r then rule else s.reg i }

def Edit.apply (s : Rules) : Edit → Except ProgramError Rules
  | .nop => .ok s
  | .column r rule => .ok (s.set r rule)
  | .cfa rule => .ok { s with cfa := rule }
  | .cfaRegister r =>
    match s.cfa with
    | .base _ d => .ok { s with cfa := .base r d }
    | _ => .error .expectedBase
  | .cfaOffset d =>
    match s.cfa with
    | .base r _ => .ok { s with cfa := .base r d }
    | _ => .error .expectedBase

def Cie.initialize (cie : Cie) : Except ProgramError Rules :=
  if cie.codeAlignment = 0 then .error .zeroAlignment
  else cie.initial.foldlM Edit.apply {}

structure Row where
  lo : Nat
  hi : Nat
  width : Width
  returnReg : Nat
  rules : Rules

def Row.covers (row : Row) (pc : Nat) : Bool :=
  decide (row.lo ≤ pc ∧ pc < row.hi)

structure State where
  rules : Rules
  saved : List Rules

/-- A state-stack entry contains CFA and register rules. Locations are never saved. -/
inductive Action where
  | update (state : State)
  | move (pc : Nat)

def step (cie : Cie) (initial : Rules) (pc : Nat) (s : State) :
    Instr → Except ProgramError Action
  | .edit e => (e.apply s.rules).map fun rules => .update { s with rules }
  | .restore r => .ok (.update { s with rules := s.rules.set r (initial.reg r) })
  | .rememberState => .ok (.update ⟨s.rules, s.rules :: s.saved⟩)
  | .restoreState =>
    match s.saved with
    | [] => .error .stackUnderflow
    | rules :: rest => .ok (.update ⟨rules, rest⟩)
  | .advance 0 => .ok (.update s)
  | .advance delta => .ok (.move (pc + delta * cie.codeAlignment))
  | .setLoc next => .ok (.move next)

def Cie.row (cie : Cie) (lo hi : Nat) (rules : Rules) : Row :=
  ⟨lo, hi, cie.width, cie.returnReg, rules⟩

/-- Execute the whole stream, including instructions after any requested PC. -/
def rows (f : Fde) (initial : Rules) (pc : Nat) (s : State) :
    List Instr → Except ProgramError (List Row)
  | [] => .ok (if pc = f.stop then [] else [f.cie.row pc f.stop s.rules])
  | i :: rest =>
    match step f.cie initial pc s i with
    | .error e => .error e
    | .ok (.update t) => rows f initial pc t rest
    | .ok (.move next) =>
      if pc < next ∧ next ≤ f.stop then
        (rows f initial next s rest).map (f.cie.row pc next s.rules :: ·)
      else .error (.invalidLocation pc next)

/-- Build a reusable interval table for one resolved frame description. -/
def Fde.compile (f : Fde) : Except ProgramError (List Row) :=
  if f.size = 0 ∨ f.cie.width.limit < f.stop then .error .invalidRange
  else f.cie.initialize.bind fun init => rows f init f.start ⟨init, []⟩ f.program

/-- Contiguous nonempty intervals in order, carrying the CIE metadata. -/
inductive Partitions (cie : Cie) : Nat → Nat → List Row → Prop where
  | nil (pc : Nat) : Partitions cie pc pc []
  | cons {a b c : Nat} {rs : List Row} (rules : Rules) (lt : a < b)
      (tail : Partitions cie b c rs) :
      Partitions cie a c (cie.row a b rules :: rs)

/-- §6.4.3 demand-driven semantics. Stop before the first move beyond the query.
The range and suffix are checked separately by compilation. -/
def prefixRules (cie : Cie) (initial : Rules) (query pc : Nat) (s : State) :
    List Instr → Except ProgramError Rules
  | [] => .ok s.rules
  | i :: rest =>
    match step cie initial pc s i with
    | .error e => .error e
    | .ok (.update t) => prefixRules cie initial query pc t rest
    | .ok (.move next) =>
      if query < next then .ok s.rules else prefixRules cie initial query next s rest

inductive CheckError where
  | uncovered | ambiguous | widthMismatch
  | recovery (cause : Error)
  deriving DecidableEq, Repr

/-- No first-match preference among overlapping FDEs, even for identical rules. -/
def lookup (table : List Row) (pc : Nat) : Except CheckError Row :=
  match table.filter (·.covers pc) with
  | [] => .error .uncovered
  | [row] => .ok row
  | _ => .error .ambiguous

/-- Validate at a sampled PC using the row's own return column and target width. -/
def validateAt (table : List Row) (pc : Nat) (m : Machine) (snap : Snapshot)
    (eval : Evaluator := rejectExpressions) : Except CheckError Unit :=
  (lookup table pc).bind fun row =>
    if row.width = m.width then
      (validate row.rules row.returnReg m snap eval).mapError CheckError.recovery
    else .error .widthMismatch

def AgreesAt (table : List Row) (pc : Nat) (m : Machine) (snap : Snapshot)
    (eval : Evaluator := rejectExpressions) : Prop :=
  ∃ row, table.filter (·.covers pc) = [row] ∧ row.width = m.width ∧
    Agrees row.rules row.returnReg m snap eval

/-- Independent observations for one instruction in an execution. -/
structure Sample where
  pc : Nat
  machine : Machine
  caller : Snapshot

inductive SampleError where
  | empty
  | failed (pc : Nat) (cause : CheckError)
  deriving DecidableEq, Repr

/-- A compiler test must supply at least one observation. Report the first
failing PC and its cause. Repeated PCs may use different machine states. -/
def validateSamples (table : List Row) (samples : List Sample)
    (eval : Evaluator := rejectExpressions) : Except SampleError Unit :=
  if samples.isEmpty then .error .empty else go samples
where
  go : List Sample → Except SampleError Unit
    | [] => .ok ()
    | x :: xs =>
      match validateAt table x.pc x.machine x.caller eval with
      | .error e => .error (.failed x.pc e)
      | .ok () => go xs

/-- Semantic correctness at a PC, stated without a compiled table. -/
def Fde.CorrectAt (f : Fde) (pc : Nat) (m : Machine) (snap : Snapshot)
    (eval : Evaluator := rejectExpressions) : Prop :=
  f.start ≤ pc ∧ pc < f.stop ∧ f.cie.width = m.width ∧
    ∃ rules, (f.cie.initialize.bind fun init =>
      prefixRules f.cie init pc f.start ⟨init, []⟩ f.program) = .ok rules ∧
      Agrees rules f.cie.returnReg m snap eval

end Silmaril.Dwarf.Frame
