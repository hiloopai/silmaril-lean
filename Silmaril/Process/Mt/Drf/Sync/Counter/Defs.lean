module

public import Silmaril.Process.Mt.Drf.Sync.Defs

/-!
# Countermodels to `Task.drfSc`, `Task.drfScSync` and `Task.drfScPrim` (definitions)

Two variants of one store-buffering process, run by threads `1` and `2` over a memory with one
writable region `[0, 64)` and no backed bytes.

* Thread `1` at pc `0` stores the byte `1` at address `10` (a plain store: under `tso` it goes
  to the store buffer), then at pc `1` loads address `20` (a plain load): pc `2` if it did not
  see `1` there, pc `3` if it did.
* Thread `2` at pc `0` calls primitive `0`, which writes the byte `1` at address `20`.
  * `fetch` variant (`v = false`): the call is offered only while address `10` does not hold
    `1` (as if address `10` were part of the instruction thread `2` fetches); the primitive's
    footprint is `{20}`, and it respects it. Thread `2` goes to pc `1`.
  * `fp` variant (`v = true`): the call is always offered; the primitive declares the empty
    footprint, returns `1` iff address `10` holds `1`, and writes address `20` anyway. Thread
    `2` goes to pc `1` on `0`, pc `2` otherwise.

In both, under `tso` thread `1` can end at pc `2` and thread `2` at pc `1` (both missed the
other's write), which no SC run reaches; and the process is race-free, because the conflicting
read of address `10` is invisible to `Race`.

Two more processes refute `Drf/Sync`'s `Task.drfScSync`, each meeting all its premises.

* **Torn** (`tx`, missing `PrimRead`): thread `1` at pc `0` takes one plain step that stores
  `1` at addresses `10` and `11` (two store events, so two store-buffer entries under `tso`),
  going to pc `1`. Thread `2` at pc `0` calls primitive `0` (`spTorn`): empty footprint, no
  effect; it returns `1` iff address `10` holds `1` and address `11` does not. Thread `2`
  goes to pc `1` on `0`, pc `2` otherwise. Under `tso` the call can run between the two
  flushes and go to pc `2`; under SC the step is atomic, so it never does.
* **Ghost** (`gx`, missing `PrimGhost`): the ghost is a number, `0` at the start. Thread `1`
  at pc `0` stores `1` at address `10` (buffered), but only while the ghost is `0`; at pc `1`
  it takes a step with no access, to pc `2` if the ghost is `0`, pc `3` otherwise. Thread
  `2` at pc `0` calls primitive `0` (`spSet`: no footprint, no byte, sets the ghost to `1`),
  going to pc `1`; there it loads address `10`, to pc `2` if it does not hold `1`, pc `3` if
  it does. Under `tso` both threads can end at pc `2` (store buffering through the ghost);
  under SC never.

One more process refutes `Drf/Sync`'s `Task.drfScPrim`, meeting all its premises.

* **Torn plain read** (`ty`): thread `1` takes the torn process's two-store step. Thread `2`
  at pc `0` has one plain step, which loads addresses `10` and `11` and goes to pc `2`; it is
  offered only while address `10` holds `1` and address `11` does not. There are no
  primitives. Under `tso` the step runs between the two flushes; under SC the memory is never
  half written, so it is never offered, and `Race` (which asks for both conflicting actions
  to be offered in one SC-reachable configuration) never sees the conflict.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Sync.Counter

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.X86.MemEvent (Event)

/-- Thread `1`'s store: one byte at address `10`. -/
def stEv : Event := ⟨.store, 10, 1, false⟩

/-- Thread `1`'s load: one byte at address `20`. -/
def ldEv : Event := ⟨.load, 20, 1, false⟩

/-- `m` with the byte `1` at address `a`. -/
def set1 (a : Nat) (m : Memory) : Memory := { m with bytes := Memory.install m.bytes a [1] }

/-- Address `a` holds the byte `1`. -/
def Is1 (m : Memory) (a : Nat) : Prop := m.bytes[a]? = some 1

instance (m : Memory) (a : Nat) : Decidable (Is1 m a) := inferInstanceAs (Decidable (_ = _))

/-- The steps of the toy ISA, variant `v`. -/
inductive CxStep : Bool → Nat → Nat → Memory → Unit → UOut Nat Unit → Prop
  | store {v m} (hp : m.permits .write 10 = true) :
      CxStep v 1 0 m () (.step 1 (some [stEv]) (set1 10 m))
  | load0 {v m} (h : ¬ Is1 m 20) : CxStep v 1 1 m () (.step 2 (some [ldEv]) m)
  | load1 {v m} (h : Is1 m 20) : CxStep v 1 1 m () (.step 3 (some [ldEv]) m)
  | fetch {m} (h : ¬ Is1 m 10) : CxStep false 2 0 m () (.prim 0 [] fun _ => 1)
  | call {m} : CxStep true 2 0 m () (.prim 0 [] fun w => if w = 0 then 1 else 2)

/-- The toy ISA, variant `v`. -/
def cx (v : Bool) : UIsa Unit where
  St := Nat
  step := CxStep v

/-- The `fetch` variant's primitive: writes address `20`, within its footprint `{20}`. -/
def spFetch : PrimSpec Unit where
  pre _ _ _ := True
  post _ _ sh ret sh2 := ret = 0 ∧ sh2 = { sh with mem := set1 20 sh.mem }
  fp _ _ a := a = 20

/-- The `fp` variant's primitive: declares no footprint, reads address `10`, writes address
`20`. -/
def spFp : PrimSpec Unit where
  pre _ _ _ := True
  post _ _ sh ret sh2 :=
    ret = (if Is1 sh.mem 10 then 1 else 0) ∧ sh2 = { sh with mem := set1 20 sh.mem }
  fp _ _ _ := False

/-- The primitive table of variant `v`: primitive `0` only. -/
def cxP (v : Bool) : PrimTable Unit := fun p =>
  if p = 0 then some (if v then spFp else spFetch) else none

/-- One writable region `[0, 64)`, no backed bytes. -/
def m0 : Memory := ⟨[⟨0, 64, ⟨true, true, false⟩⟩], {}⟩

/-- Threads `1` and `2` running at pcs `p1` and `p2`. -/
def thf (p1 p2 : Nat) : Nat → Option (TRec Nat) := fun t =>
  if t = 1 then some { st := .run p1 } else if t = 2 then some { st := .run p2 } else none

/-- The start: both threads at pc `0`. -/
def cxC0 : MtCfg Nat Unit sc.S := ⟨thf 0 0, m0, {}, (), true, none⟩

/-! ## The torn process -/

/-- Thread `1`'s second store: one byte at address `11`. -/
def stEv' : Event := ⟨.store, 11, 1, false⟩

/-- The steps of the torn process. -/
inductive TxStep : Nat → Nat → Memory → Unit → UOut Nat Unit → Prop
  | store {m} (h10 : m.permits .write 10 = true) (h11 : m.permits .write 11 = true) :
      TxStep 1 0 m () (.step 1 (some [stEv, stEv']) (set1 11 (set1 10 m)))
  | call {m} : TxStep 2 0 m () (.prim 0 [] fun w => if w = 0 then 1 else 2)

/-- The torn process's ISA. -/
def tx : UIsa Unit where
  St := Nat
  step := TxStep

/-- The torn process's primitive: no footprint, no effect; returns `1` iff address `10` holds
`1` and address `11` does not. -/
def spTorn : PrimSpec Unit where
  pre _ _ _ := True
  post _ _ sh ret sh2 := ret = (if Is1 sh.mem 10 ∧ ¬ Is1 sh.mem 11 then 1 else 0) ∧ sh2 = sh
  fp _ _ _ := False

/-- The torn process's primitive table: primitive `0` only. -/
def txP : PrimTable Unit := fun p => if p = 0 then some spTorn else none

/-! ## The ghost process -/

/-- Thread `2`'s load: one byte at address `10`. -/
def ldEv' : Event := ⟨.load, 10, 1, false⟩

/-- The steps of the ghost process. -/
inductive GxStep : Nat → Nat → Memory → Nat → UOut Nat Nat → Prop
  | store {m} (hp : m.permits .write 10 = true) :
      GxStep 1 0 m 0 (.step 1 (some [stEv]) (set1 10 m))
  | peek0 {m} : GxStep 1 1 m 0 (.step 2 (some []) m)
  | peek1 {m g} (h : g ≠ 0) : GxStep 1 1 m g (.step 3 (some []) m)
  | call {m g} : GxStep 2 0 m g (.prim 0 [] fun _ => 1)
  | load0 {m g} (h : ¬ Is1 m 10) : GxStep 2 1 m g (.step 2 (some [ldEv']) m)
  | load1 {m g} (h : Is1 m 10) : GxStep 2 1 m g (.step 3 (some [ldEv']) m)

/-- The ghost process's ISA. -/
def gx : UIsa Nat where
  St := Nat
  step := GxStep

/-- The ghost process's primitive: no footprint, no byte; sets the ghost to `1`. -/
def spSet : PrimSpec Nat where
  pre _ _ _ := True
  post _ _ sh ret sh2 := ret = 0 ∧ sh2 = { sh with g := 1 }
  fp _ _ _ := False

/-- The ghost process's primitive table: primitive `0` only. -/
def gxP : PrimTable Nat := fun p => if p = 0 then some spSet else none

/-- The start of the ghost process: both threads at pc `0`, ghost `0`. -/
def gxC0 : MtCfg Nat Nat sc.S := ⟨thf 0 0, m0, {}, 0, true, none⟩

/-! ## The torn plain read -/

/-- Thread `2`'s second load: one byte at address `11`. -/
def ldEv11 : Event := ⟨.load, 11, 1, false⟩

/-- The steps of the torn plain-read process: thread `1`'s two-store step of the torn
process, and a plain step of thread `2` that loads addresses `10` and `11` and is offered only
while address `10` holds `1` and address `11` does not. -/
inductive TyStep : Nat → Nat → Memory → Unit → UOut Nat Unit → Prop
  | store {m} (h10 : m.permits .write 10 = true) (h11 : m.permits .write 11 = true) :
      TyStep 1 0 m () (.step 1 (some [stEv, stEv']) (set1 11 (set1 10 m)))
  | peek {m} (h10 : Is1 m 10) (h11 : ¬ Is1 m 11) :
      TyStep 2 0 m () (.step 2 (some [ldEv', ldEv11]) m)

/-- The torn plain-read process's ISA. -/
def ty : UIsa Unit where
  St := Nat
  step := TyStep

/-- The torn plain-read process has no primitives. -/
def tyP : PrimTable Unit := fun _ => none

end Silmaril.Process.Mt.Sync.Counter
