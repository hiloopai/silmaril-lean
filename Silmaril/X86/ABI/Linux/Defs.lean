module

public import Silmaril.X86.ABI.Linux.Registers
public import Silmaril.X86.ABI.Linux.Effects

/-! Linux x86 syscall ABI, with and without user memory. The materialized
pre/post syntax records observed data and residual obligations. Its relation
to machine states is observational and has no kernel transition premise. -/

@[expose] public section

namespace Silmaril.X86.ABI.Linux

structure Precondition (s : Signature) where
  args : Arguments s
  objects : Footprint s.mode

structure Postcondition (s : Signature) where
  result : ReturnValue s
  objects : Footprint s.mode

def Arguments.pre {s : Signature} (a : Arguments s) (before : Snapshot := .empty)
    (limits : Limits := {}) : Precondition s :=
  let q : Query s := { args := a, before, limits }
  ⟨a, q.footprint⟩

def Arguments.post {s : Signature} (a : Arguments s) (result : ReturnValue s)
    (before after : Snapshot := .empty) (limits : Limits := {}) : Postcondition s :=
  let q : Query s := { args := a, result := some result, before, after, limits }
  ⟨result, q.footprint⟩

def Arguments.Represents {s : Signature} (a : Arguments s) (st : State) : Prop :=
  dispatch s.mode.entry (observe s.mode.entry st) = .known s a

def ReturnValue.Represents {s : Signature} (r : ReturnValue s) (st : State) : Prop :=
  decodeReturn s (st.read .rax) = some r

def Precondition.Represents {s : Signature} (p : Precondition s) (st : State)
    (mem : Process.Memory) (limits : Limits := {}) : Prop :=
  p.args.Represents st ∧ p.args.pre (.ofMemory mem .read) limits = p

def Postcondition.Represents {s : Signature} (p : Postcondition s) (a : Arguments s)
    (st : State) (before after : Process.Memory) (limits : Limits := {}) : Prop :=
  p.result.Represents st ∧
    a.post p.result (.ofMemory before .read) (.written before after) limits = p

def enrich (req : Call Arguments) (before : Snapshot := .empty)
    (limits : Limits := {}) : Call Precondition :=
  req.map fun _ a => a.pre before limits

def erase (req : Call Precondition) : Call Arguments :=
  req.map fun _ p => p.args

def dispatchWith (entry : Entry) (raw : RawEntry) (before : Snapshot := .empty)
    (limits : Limits := {}) : Call Precondition :=
  enrich (dispatch entry raw) before limits

def Call.mode {F : Signature → Type} : Call F → Mode
  | .known s _ => s.mode
  | .unknown e raw => e.mode raw.eax

def Call.objects (req : Call Precondition) : Footprint req.mode :=
  match req with
  | .known _ p => p.objects
  | .unknown _ raw => [.pending ⟨none, none, .unknownSelector raw.eax⟩]

/-- The register-only query does not need snapshots. -/
def Call.ranges (req : Call Arguments) : Footprint req.mode :=
  match req with
  | .known _ a => a.pre.objects
  | .unknown _ raw => [.pending ⟨none, none, .unknownSelector raw.eax⟩]

def memory : Process.TypedSyscall.Signature where
  Request := Call Precondition
  Response
    | .known s _ => Postcondition s
    | .unknown .. => Word

def Call.reply? (req : Call Arguments) (rax : Word) : Option (registers.Response req) :=
  match req with
  | .known s _ => decodeReturn s rax
  | .unknown .. => some rax

def Call.replyRanges (req : Call Arguments) (reply : registers.Response req) :
    Footprint req.mode :=
  match req with
  | .known _ a => (a.post reply).objects
  | .unknown _ raw => [.pending ⟨none, none, .unknownSelector raw.eax⟩]

/-- Supply the original snapshot again to resolve pre-state pointers, even
when a result buffer has overwritten the descriptor or aliases another one.
This raw helper does not check agreement with the snapshot or limits used
for the entry tree. Precondition.Represents and Postcondition.Represents
can enforce agreement using the same initial memory and limits. -/
def Call.replyWith? (req : Call Precondition) (rax : Word)
    (before after : Snapshot := .empty) (limits : Limits := {}) : Option (memory.Response req) :=
  match req with
  | .known s p => (decodeReturn s rax).map fun r => p.args.post r before after limits
  | .unknown .. => some rax

def Call.replyObjects (req : Call Precondition) (reply : memory.Response req) :
    Footprint req.mode :=
  match req with
  | .known _ _ => reply.objects
  | .unknown _ raw => [.pending ⟨none, none, .unknownSelector raw.eax⟩]

/-- The process library's request translation and contravariant reply projection. -/
def withMemory (before : Snapshot) (limits : Limits := {}) : registers.Hom memory where
  request := fun req => enrich req before limits
  response
    | .known _ _, post => post.result
    | .unknown .., rax => rax

end Silmaril.X86.ABI.Linux
