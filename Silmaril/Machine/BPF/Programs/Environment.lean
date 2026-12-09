module

public import Silmaril.Machine.BPF.Programs.Context
public import Silmaril.Machine.BPF.Programs.Returns

/-! Hook-specific call permissions and three levels of observation of a finite invocation. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Programs

/-- A kfunc is resolved in a particular BTF object (including its build/version).
The object token and the function's type ID are supplied by the host. -/
inductive Callee where
  | helper (id : Nat)
  | kfunc (object : Nat) (typeId : UInt32)
  deriving DecidableEq, Repr

structure Requirements where
  gplOnly : Bool := false
  maySleep : Bool := false

/-- One enabled hook in a particular configuration. The host supplies a resolved
allowlist, including all target-, license- and configuration-dependent restrictions. -/
structure Profile where
  hook : Hook
  schema : List Field := []
  resolve : Callee → Option Requirements := fun _ => none
  gplCompatible : Bool := false
  sleepable : Bool := false
  jitKfunc : Bool := false

/-- Selected necessary family checks for the profiles here. EXT inherits a target
environment. All remaining checks are the responsibility of the resolver. -/
def helperFamily (p : ProgType) (id : Nat) : Bool :=
  if p = .ext then true else
  match id with
  | 44 | 54 | 65 | 189 | 190 => p == .xdp
  | 59 => p == .sockOps
  | 77 | 78 | 92 => p == .lircMode2
  | 82 => p == .skReuseport
  | 166 | 168 => p == .syscall
  | _ => true

def Profile.supports (p : Profile) : Callee → Bool
  | .helper id => id != 0 && id < 212 && helperFamily p.hook.contract.progType id
  | .kfunc _ id => id != 0 && p.jitKfunc && p.gplCompatible

def Profile.allows (p : Profile) (c : Callee) : Bool :=
  p.supports c &&
    match p.resolve c with
    | none => false
    | some r => (!r.gplOnly || p.gplCompatible) && (!r.maySleep || p.sleepable)

/-- A transcript includes observations so an adapter can check reads and call results.
The context is implicit in the host-call interface. -/
inductive Event where
  | read (offset width : Nat) (value : Value)
  | write (offset width : Nat) (value : Value)
  | call (callee : Callee) (args : List Value) (result : Value)
  deriving DecidableEq, Repr

def Profile.permits (p : Profile) : Event → Bool
  | .call c _ _ => p.allows c
  | .read o n v => (field? (p.hook.fields p.schema) o n).any (fun f => f.kind.accepts v)
  | .write o n v => (field? (p.hook.fields p.schema) o n).any
      (fun f => f.writable && f.kind.accepts v)

/-- Partial whole-field store indexed by byte offset. -/
abbrev Store := Nat → Option Value

def Store.put (m : Store) (offset : Nat) (value : Value) : Store :=
  fun i => if i = offset then some value else m i

structure State (α : Type) where
  ctx : Store
  host : α

/-- A partial implementation can also model effects on context, map or packet state. -/
abbrev Handler (α : Type) :=
  Callee → List Value → State α → Option (Value × State α)

variable {α β : Type}

/-- State effects alone. Permission checks are factored out and enforced by replay and Run. -/
def effect? (handle : Handler α) (s : State α) : Event → Option (State α)
  | .read o _ v => if s.ctx o = some v then some s else none
  | .write o _ v => some { s with ctx := s.ctx.put o v }
  | .call c args v => do
      let (result, next) ← handle c args s
      if result = v then some next else none

def replay? (p : Profile) (handle : Handler α) (s : State α) : List Event → Option (State α)
  | [] => some s
  | e :: es => if p.permits e then
      (effect? handle s e).bind (fun t => replay? p handle t es) else none

def invoke? (p : Profile) (handle : Handler α) (s : State α)
    (events : List Event) (word : UInt64) : Option (State α × Verdict) := do
  let t ← replay? p handle s events
  let verdict ← p.hook.exit? word
  return (t, verdict)

/-- Effect relations may be nondeterministic. All layers share the same permission gate. -/
abbrev Model (α : Type) := α → Event → α → Prop

def concrete (handle : Handler α) : Model (State α) :=
  fun s e t => effect? handle s e = some t

/-- Track context, allowing an arbitrary context change at a permitted host call. -/
def contextOnly : Model Store
  | s, .read o _ v, t => s o = some v ∧ t = s
  | s, .write o _ v, t => t = s.put o v
  | _, .call .., _ => True

/-- Forget all data dependencies. -/
def permissionsOnly : Model Unit := fun _ _ _ => True

inductive Run (p : Profile) (step : Model α) : α → List Event → α → Prop where
  | nil (s : α) : Run p step s [] s
  | cons {s t u : α} {e : Event} {es : List Event} :
      p.permits e = true → step s e t → Run p step t es u → Run p step s (e :: es) u

def Invocation (p : Profile) (step : Model α) (s : α) (es : List Event)
    (word : UInt64) (t : α) (v : Verdict) : Prop :=
  Run p step s es t ∧ p.hook.exit? word = some v

/-- Forward simulation, preserving the observed event and allowing state abstraction. -/
def Simulates (a : Model α) (b : Model β) (rel : α → β → Prop) : Prop :=
  ∀ s u e t, rel s u → a s e t → ∃ v, b u e v ∧ rel t v

end Silmaril.Machine.BPF.Programs
