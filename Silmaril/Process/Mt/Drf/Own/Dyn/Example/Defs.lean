module

public import Silmaril.Process.Mt.Drf.Own.Dyn.Defs

/-!
# Ownership transfer through a release and an acquire (example)

A toy ISA `tr` run by threads `1` and `2` over a memory with one writable region `[0, 64)`.
Byte `10` is a buffer handed from thread `1` to thread `2`; byte `20` is a flag.

* Thread `1`: at pc `0` it stores the byte `1` at address `10` (a plain store: under `tso` it
  goes to its store buffer); at pc `1` it calls the primitive `release` (`0`), which sets the
  flag (footprint `{20}`); at pc `2` it has no step.
* Thread `2`: at pc `0` it calls the primitive `acquire` (`1`), which has an outcome only once
  the flag is set (footprint `{20}`; until then thread `2` is blocked); at pc `1` it stores the
  byte `2` at address `10`, plain; at pc `2` it has no step.

Ownership (`trOwn`) is read off the SC configuration: byte `10` belongs to thread `1` until
thread `1` has released (is at pc `2`), and to thread `2` from then on. So it moves at thread
`1`'s synchronising `release`, and under `tso` thread `1`'s pending store to byte `10` must be
drained before it.

`Drf/Own/Dyn/Example/Thms` proves the process is in the dynamically owned fragment
(`trDDisc`), is in no static fragment (`tr_not_static`: both threads store to byte `10`),
and runs the transfer under `tso`.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own.Dyn.Example

open Silmaril.Process (Memory Byte)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.X86.MemEvent (Event)

/-- A one-byte store at address `10`. -/
def stEv : Event := ⟨.store, 10, 1, false⟩

/-- `m` with byte `v` at address `a`. -/
def setb (a : Nat) (v : Byte) (m : Memory) : Memory := { m with bytes := Memory.install m.bytes a [v] }

/-- The steps of the toy ISA. -/
inductive TrStep : Nat → Nat → Memory → Unit → UOut Nat Unit → Prop
  | store1 {m : Memory} (hp : m.permits .write 10 = true) :
      TrStep 1 0 m () (.step 1 (some [stEv]) (setb 10 1 m))
  | release {m : Memory} : TrStep 1 1 m () (.prim 0 [] fun _ => 2)
  | acquire {m : Memory} : TrStep 2 0 m () (.prim 1 [] fun _ => 1)
  | store2 {m : Memory} (hp : m.permits .write 10 = true) :
      TrStep 2 1 m () (.step 2 (some [stEv]) (setb 10 2 m))

/-- The toy ISA. -/
def tr : UIsa Unit where
  St := Nat
  step := TrStep

/-- `release`: sets the flag. -/
def spRelease : PrimSpec Unit where
  pre _ _ _ := True
  post _ _ sh ret sh2 := ret = 0 ∧ sh2 = { sh with mem := setb 20 1 sh.mem }
  fp _ _ a := a = 20

/-- `acquire`: returns once the flag is set (blocks until then). -/
def spAcquire : PrimSpec Unit where
  pre _ _ _ := True
  post _ _ sh ret sh2 := ret = 0 ∧ sh.mem.bytes[20]? = some 1 ∧ sh2 = sh
  fp _ _ a := a = 20

/-- The primitives: `release` (`0`) and `acquire` (`1`). -/
def trP : PrimTable Unit := fun p =>
  if p = 0 then some spRelease else if p = 1 then some spAcquire else none

/-- Thread `1` has released. -/
def Released (A : MtCfg Nat Unit sc.S) : Prop := A.th 1 = some { st := .run 2 }

/-- **Dynamic ownership**: byte `10` is thread `1`'s until it has released, thread `2`'s after. -/
def trOwn (A : MtCfg Nat Unit sc.S) : Owner := fun u a =>
  a = 10 ∧ ((u = 1 ∧ ¬ Released A) ∨ (u = 2 ∧ Released A))

/-- One writable region `[0, 64)`, no backed bytes. -/
def m0 : Memory := ⟨[⟨0, 64, ⟨true, true, false⟩⟩], {}⟩

/-- Threads `1` and `2` running at pcs `p1` and `p2`. -/
def thf (p1 p2 : Nat) : Nat → Option (TRec Nat) := fun t =>
  if t = 1 then some { st := .run p1 } else if t = 2 then some { st := .run p2 } else none

/-- The start: both threads at pc `0`. -/
def trC0 : MtCfg Nat Unit sc.S := ⟨thf 0 0, m0, {}, (), true, none⟩

end Silmaril.Process.Mt.Own.Dyn.Example
