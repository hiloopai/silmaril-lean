module

public import Silmaril.Machine.BPF.SpecialMaps.Config

/-! Sequential record protocol. Tickets are absolute header positions within one ring. -/

@[expose] public section

namespace Silmaril.Machine.BPF.SpecialMaps

open Maps (Bytes)


namespace Ring

inductive Producer where
  | bpf | user
  deriving DecidableEq, Repr

inductive Phase where
  | busy | discarded | ready (payload : Bytes)
  deriving DecidableEq, Repr

def extent (size : Nat) : Nat := 8 + Maps.stride size

structure Record where
  ticket : Nat
  size : Nat
  phase : Phase := .busy
  deriving DecidableEq, Repr

def Record.lenWord (r : Record) : UInt32 :=
  r.size.toUInt32 ||| match r.phase with
    | .busy => 0x80000000
    | .discarded => 0x40000000
    | .ready _ => 0

structure Buffer where
  side : Producer
  capacity : Nat
  consumer : Nat := 0
  producer : Nat := 0
  records : List Record := []
  deriving DecidableEq, Repr

def Buffer.used (b : Buffer) : Nat := b.producer - b.consumer

def Buffer.limit (b : Buffer) : Nat :=
  if b.side == .bpf then b.capacity - 1 else b.capacity

def Buffer.offset (b : Buffer) (ticket : Nat) : Nat := ticket % b.capacity

/-- Records cover a contiguous interval in reservation order. -/
def Chain (start : Nat) : List Record → Nat → Prop
  | [], last => start = last
  | r :: rs, last => r.ticket = start ∧ Chain (start + extent r.size) rs last

def Buffer.Valid (b : Buffer) : Prop :=
  Chain b.consumer b.records b.producer ∧ b.used ≤ b.limit

def query (b : Buffer) (flags : UInt64) : Nat :=
  match flags.toNat with
  | 0 => b.used
  | 1 => b.capacity
  | 2 => b.consumer
  | 3 => b.producer
  | _ => 0

/-- Internal causes for rejection. The BPF pointer API erases these to NULL.
In a well-formed stream the consumer never passes a pending reservation. -/
def reserve (b : Buffer) (size : Nat) : Result (Buffer × Nat) :=
  if size ≥ 2^30 || extent size > b.capacity then .error (.common .tooBig)
  else if b.used + extent size > b.limit then .error .noSpace
  else .ok ({ b with
    producer := b.producer + extent size,
    records := b.records ++ [⟨b.producer,size,.busy⟩] }, b.producer)

def bpfReserve (b : Buffer) (size flags : UInt64) : Option (Buffer × Nat) :=
  if b.side != .bpf || flags != 0 then none else (reserve b size.toNat).toOption

def userReserve (b : Buffer) (size : UInt32) : Result (Buffer × Nat) :=
  if b.side != .user then .error (.common .outside) else reserve b size.toNat

def wake (flags : UInt64) (adaptive : Bool) : Bool :=
  flags &&& 2 != 0 || (flags &&& 1 == 0 && adaptive)

/-- Submit with the supplied bytes, or discard with none. Reject stale
tickets and second commits as outside the protocol. -/
def commit (b : Buffer) (ticket : Nat) (data : Option Bytes) (flags : UInt64 := 0) :
    Result (Buffer × Bool) := do
  if b.side == .user && flags != 0 then throw (.common .outside)
  let some r := b.records.find? (·.ticket == ticket) | throw (.common .outside)
  if r.phase != .busy || data.any (·.length != r.size) then throw (.common .outside)
  let phase := (data.map Phase.ready).getD .discarded
  let records := b.records.map fun t => if t.ticket == ticket then { t with phase } else t
  return ({ b with records }, b.side == .bpf && wake flags (b.consumer == ticket))

def output (b : Buffer) (v : Bytes) (flags : UInt64) : Result (Buffer × Bool) := do
  if b.side != .bpf then throw (.common .outside)
  if flags > 3 then throw (.common .invalid)
  let .ok (b',t) := reserve b v.length | throw .again
  commit b' t (some v) flags

/-- Empty and BUSY stop consumption. A consumed discard advances without
delivering a payload. -/
def consume (b : Buffer) : Option (Buffer × Option Bytes) := do
  let r :: rest := b.records | none
  let next := { b with consumer := b.consumer + extent r.size, records := rest }
  match r.phase with
  | .busy => none
  | .discarded => some (next,none)
  | .ready v => some (next,some v)

structure Drain where
  buffer : Buffer
  delivered : List Bytes := []
  notify : Bool := false
  error : Option Error := none
  deriving DecidableEq, Repr

/-- Callback returning true stops after this sample. Preserve progress even
on a later sample too large for a dynptr. -/
def drainLoop (stop : Bytes → Bool) : Nat → Buffer → Drain
  | 0, b => { buffer := b }
  | fuel+1, b =>
    if b.records.head?.any (·.size ≥ 2^24) then
      { buffer := b, error := some (.common .tooBig) }
    else match consume b with
    | none => { buffer := b }
    | some (b', none) => drainLoop stop fuel b'
    | some (b', some v) =>
      let rest := if stop v then { buffer := b' } else drainLoop stop fuel b'
      { rest with delivered := v :: rest.delivered }

def userDrain (b : Buffer) (stop : Bytes → Bool) (flags : UInt64) : Drain :=
  if b.side != .user then { buffer := b, error := some (.common .outside) }
  else if flags > 3 then { buffer := b, error := some (.common .invalid) }
  else
    let d := drainLoop stop (min (128 * 1024) b.records.length) b
    { d with notify := wake flags (d.buffer.consumer != b.consumer) }

end Ring

end Silmaril.Machine.BPF.SpecialMaps
