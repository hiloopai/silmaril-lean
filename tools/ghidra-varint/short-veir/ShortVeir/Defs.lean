module

public import ShortVeir.Representation

/-! Caller-facing observation of the upstream function and its executed edges. -/

@[expose] public section

namespace ShortVeir
open Veir Silmaril.Machine.Ghidra.Varint
open Codec (State Event)
open Short (Call)
open Monotonicity (Machine)

def arguments : Call → Option Values
  | .length _ => none
  | .put x => some (inputs 192 x.toNat)
  | .get => some (inputs 272 0)

def unsigned : RuntimeValue → Option Nat
  | .int 64 (.val v) => some v.toNat
  | _ => none

def decodeEvent (xs : Values) : Option Event := do
  let [k,t,p,n,v] ← xs.toList.mapM unsigned | none
  let kind ← [Codec.Kind.load, .store][k]?
  let tag ← [Codec.Tag.buffer, .result, .scratch][t]?
  return ⟨kind, tag, p, n, v⟩

def appendTape (es : Array Event) : List Values → Option (Array Event)
  | [] => some es
  | row :: rows => (decodeEvent row).bind fun e => appendTape (es.push e) rows

/-- Check the entire physical window, preserved external suffix, successful
return fields and freshly executed event tape. No specification is consulted. -/
def Reports (s : State) (tape : List Values) (u : MemoryState) (ys : Values)
    (n : UInt64) (t : State) :=
  Outputs n.toNat ys ∧ t.base = s.base ∧ Suffix s.bytes t.bytes ∧ Represents t.bytes u ∧
    appendTape s.events tape = some t.events

variable {ctx : WfIRContext OpCode} {fn : OperationPtr}

/-- Upstream invocation on the given physical memory. Start a fresh SSA
scope for each call and record events from the very same block execution. -/
def Executes (cert : Accepted ctx fn) (call : Call) (s : State) (m : MemoryState)
    (ticks : Nat) (n : UInt64) (t : State) (u : MemoryState) :=
  ∃ args tape ys, arguments call = some args ∧
    Walk ctx emitted.entry args ⟨.empty ctx, m⟩ ticks tape u ys ∧
    invoke cert args m = .ok (u, ys) ∧ Reports s tape u ys n t

/-- All completed successful observations, allowing any representing memory.
Termination and the absence of failed or malformed returns are proved separately. -/
def target (cert : Accepted ctx fn) : Machine Call := fun c s l y =>
  l = CodecOracle.layout ∧ ∃ m ticks n t u, Represents s.bytes m ∧
    Executes cert c s m ticks n t u ∧ y = .ok (n,t)

/-- Consecutive successful calls reuse the *same* physical post-memory.
The program controls the calls and the external choice. -/
inductive Threads (cert : Accepted ctx fn) :
    Monotonicity.Program Call → State → MemoryState → List UInt64 → State → MemoryState → Prop
  | skip : Threads cert .skip s m [] s m
  | call (step : Executes cert c s m ticks n t u) : Threads cert (.call c) s m [n] t u
  | left (step : Threads cert p s m ns t u) : Threads cert (.choice p q) s m ns t u
  | right (step : Threads cert q s m ns t u) : Threads cert (.choice p q) s m ns t u
  | seq (first : Threads cert p s m ns t u) (last : Threads cert q t u ms r v) :
      Threads cert (.seq p q) s m (ns ++ ms) r v

/-- Exact upstream result and memory, with the unique tape from the
same block path. The register suffix must be nonpoison. -/
def Returns (cert : Accepted ctx fn) (args : Values) (m : MemoryState)
    (ticks : Nat) (tape : List Values) (u : MemoryState) (count : Nat) : Prop :=
  ∃ ys, Walk ctx emitted.entry args ⟨.empty ctx, m⟩ ticks tape u ys ∧
    interpretFunction (FunctionOp.of fn ctx.raw (header cert).2.1) args m (header cert).1 =
      .ok (u, ys) ∧ Outputs count ys

end ShortVeir
