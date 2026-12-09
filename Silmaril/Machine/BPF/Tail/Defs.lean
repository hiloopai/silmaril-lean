module

public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Maps.Defs
public import Silmaril.Machine.BPF.Programs.Defs

/-! Linux v6.18 tail calls over a fixed, finite set of loaded programs.
See docs/projects/bpf/Tail.md for the admission and observation assumptions. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Tail
open ISA (Imm)
open ISA.Extended (Concrete KfuncId)
open Extended (State Word)
variable {n : Nat} {σ : Type}

def helperId : Imm := 12
def limit : Nat := 33

/-- These profiles select only the point at which an attempt costs one count. -/
inductive Engine where
  | interpreter | x86Indirect
  deriving DecidableEq, Repr

/-- Exact hook equality is a conservative restriction. The raw load attribute
is separate from the hook's link kind. -/
structure Owner where
  hook : Programs.Hook
  expectedAttach : UInt32
  engine : Engine := .interpreter
  xdpHasFrags : Bool := false
  deriving DecidableEq, Repr

structure Image where
  owner : Owner
  code : List Concrete
  config : Extended.Config := {}

/-- A snapshot of resolved references. An occupied slot names a loaded image. -/
structure ProgArray (n : Nat) where
  owner : Owner
  capacity : UInt32
  positive : capacity ≠ 0
  slot : Fin capacity.toNat → Option (Fin n)

/-- The zero-flag subset of the UAPI declaration. FD resolution is external. -/
def ProgArray.ofSpec? (spec : Maps.Spec) (owner : Owner)
    (slot : Fin spec.maxEntries.toNat → Option (Fin n)) : Option (ProgArray n) :=
  if spec.kind = .progArray ∧ spec.keySize = 4 ∧ spec.valueSize = 4 ∧ spec.flags = 0 then
    if h : spec.maxEntries ≠ 0 then some ⟨owner, spec.maxEntries, h, slot⟩ else none
  else none

structure Platform (n : Nat) (σ : Type) where
  image : Fin n → Image
  arrays : Word → Option (ProgArray n)
  ctx : Word
  /-- Caller-supplied guard for helper availability, provenance and resources. -/
  admit : Fin n → State σ → Bool

/-- Kept outside the VM world so external replies cannot reset the budget.
`jumps` observes successful transfers, including self-transfers. -/
structure Cursor (n : Nat) where
  active : Fin n
  charged : Nat := 0
  jumps : Nat := 0
  deriving DecidableEq, Repr

def Cursor.Bounded (c : Cursor n) : Prop :=
  c.jumps ≤ c.charged ∧ c.charged ≤ limit

/-- Only a top-level caller with the invocation's context and an array of
the same owner is in this profile. R3 supplies an unsigned 32-bit index. -/
def arguments (p : Platform n σ) (c : Cursor n) (s : State σ) :
    Extended.Check (ProgArray n × Imm) := do
  let ctx ← s.regs.get 1
  let handle ← s.regs.get 2
  let index ← s.regs.get 3
  let some a := p.arrays handle | throw (.rejected .external)
  if ctx ≠ p.ctx ∨ !s.callers.isEmpty ∨ a.owner ≠ (p.image c.active).owner ∨
      !p.admit c.active s then throw (.rejected .external)
  return (a, index.setWidth 32)

/-- RET_VOID leaves R0–R5 unreadable. The frame and saved registers survive. -/
def fallthrough (s : State σ) : State σ :=
  { s with pc := s.pc + 1, regs := fun r => if r.toNat ≤ 5 then none else s.regs r }

def probe (p : Platform n σ) (c : Cursor n) (s : State σ) (a : ProgArray n)
    (index : Imm) : Cursor n × Extended.StepResult σ :=
  if h : index.toNat < a.capacity.toNat ∧ c.charged < limit then
    match a.slot ⟨index.toNat, h.1⟩ with
    | none =>
      let next := if a.owner.engine = .interpreter then { c with charged := c.charged + 1 } else c
      (next, .next (fallthrough s))
    | some dst =>
      if (p.image dst).owner = a.owner then
        (⟨dst, c.charged + 1, c.jumps + 1⟩, .next (Extended.initial s.world p.ctx))
      else (c, .stop (.fault (.rejected .external)) s)
  else (c, .next (fallthrough s))

def tailCall (p : Platform n σ) (c : Cursor n) (s : State σ) :
    Cursor n × Extended.StepResult σ :=
  match arguments p c s with
  | .error e => (c, .stop (.fault e) s)
  | .ok (a, index) => probe p c s a index

/-- Intercept only static helper 12. Kfunc IDs inhabit a separate namespace. -/
def step (p : Platform n σ) (choose : Extended.Oracle Imm KfuncId σ)
    (c : Cursor n) (s : State σ) : Cursor n × Extended.StepResult σ :=
  let img := p.image c.active
  match Extended.dispatch img.config img.code s with
  | .pure r => (c, r)
  | .call req =>
    if req.target = .inl helperId then tailCall p c s
    else (c, Extended.resume s (choose req))

/-- One instruction costs one step. Fuel and driver time span all transfers. -/
def run (p : Platform n σ) (d : Extended.Driver Imm KfuncId σ) :
    Nat → Cursor n → State σ → Cursor n × Extended.RunResult σ
  | 0, c, s => (c, .exhausted s)
  | fuel + 1, c, s =>
    match step p (d 0) c s with
    | (c', .stop why t) => (c', .stop why t)
    | (c', .next t) => run p d.tail fuel c' t

def invoke (p : Platform n σ) (d : Extended.Driver Imm KfuncId σ) (fuel : Nat)
    (entry : Fin n) (world : Extended.World σ) : Cursor n × Extended.RunResult σ :=
  run p d fuel { active := entry } (Extended.initial world p.ctx)

/-- Require permitted replies only for ordinary calls on the actual path. -/
def Follows (p : Platform n σ) (env : Extended.Environment Imm KfuncId σ)
    (d : Extended.Driver Imm KfuncId σ) : Nat → Cursor n → State σ → Prop
  | 0, _, _ => True
  | fuel + 1, c, s =>
    let img := p.image c.active
    (Extended.fetch img.code s.pc ≠ some (.helper helperId) →
      Extended.Admits img.config img.code env (d 0) s) ∧
    match step p (d 0) c s with
    | (_, .stop ..) => True
    | (c', .next t) => Follows p env d.tail fuel c' t

def Run (p : Platform n σ) (env : Extended.Environment Imm KfuncId σ)
    (fuel : Nat) (c : Cursor n) (s : State σ) (r : Cursor n × Extended.RunResult σ) : Prop :=
  ∃ d, Follows p env d fuel c s ∧ run p d fuel c s = r

end Silmaril.Machine.BPF.Tail
