module

public import Silmaril.Machine.X86.SqliteVarint.Thms
public import Silmaril.Machine.X86.SqliteVarint.Short.Defs
public import Silmaril.Machine.X86.SqliteVarint.Short.Image
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
import Silmaril.Proofs.Machine.X86.SqliteVarint.Bridge

/-! Native success, physical memory composition, and behavior inclusion.
No agreement or successful translation is assumed at a call site. -/

public section

namespace Silmaril.X86.SqliteVarint

open Silmaril.Process (Memory)
open Silmaril.Machine.Ghidra.Varint
open Short (Call)
open Monotonicity

variable {p q : Program Call} {c : Call} {s t : Codec.State} {m u : Memory}

/-- Every caller with the stated extent has a native representation, including holes. -/
theorem representable (base : s.base = 0) (size : 80 ≤ s.bytes.size) :
    ∃ m, Represents s m :=
  Proofs.Machine.X86.SqliteVarint.representable base size

/-- A caller with both links and the overlong input 80 00. -/
theorem common_inhabited : common witness layout :=
  Proofs.Machine.X86.SqliteVarint.inhabited

/-- For every representing memory the native interpreter succeeds. The full
post-state and ordered tape equal the short specification. -/
theorem execution (h : Ready c s) (rep : Represents s m) :
    ∃ n t u, Reports c s m n t u ∧ Short.callSpec c s layout = .ok (n, t) ∧
      (Input .get s ∨ sp c = 72 → Input .get t) :=
  Proofs.Machine.X86.SqliteVarint.physical h rep

theorem reports_unique {n n' t' u'} (h : Reports c s m n t u) (h' : Reports c s m n' t' u') :
    (n, t, u) = (n', t', u') :=
  Proofs.Machine.X86.SqliteVarint.reports_unique h h'

theorem call_spec (h : Ready c s) (y : Reply) :
    native c s layout y ↔ y = Short.callSpec c s layout :=
  Proofs.Machine.X86.SqliteVarint.call_spec h y

/-- The codec interpreter validates the whole lift and excludes exhausted fuel. -/
theorem call_iff (h : Ready c s) (y : Reply) :
    native c s layout y ↔ pcode (lower c) s layout y :=
  (call_spec h y).trans (pcode_exact c s layout (Proofs.Machine.X86.SqliteVarint.allowed h) y).symm

theorem admitted (h : Scoped p s) : Admitted p s layout ∧ VexGhidra.SucceededOn p s layout :=
  Proofs.Machine.X86.SqliteVarint.admitted h

theorem closed (h : Supported p) (hs : common s layout) :
    Scoped p s ∧ ∀ ns t, spec p s layout (.ok (ns, t)) → common t layout :=
  Proofs.Machine.X86.SqliteVarint.closed h hs

/-- Every outcome has a replay starting from this very memory, including
sequences with externally chosen branches. Faults have no witness here. -/
theorem threaded (h : Scoped p s) (r : Represents s m) (y : Monotonicity.Outcome) :
    runs native p s layout y ↔
      ∃ ns t u, y = .ok (ns, t) ∧ Threads p s m ns t u ∧ Represents t u :=
  Proofs.Machine.X86.SqliteVarint.threaded h r y

theorem completed (h : Scoped p s) (r : Represents s m) :
    ∃ ns t u, Threads p s m ns t u ∧ Represents t u ∧ Framed layout s t :=
  Proofs.Machine.X86.SqliteVarint.completed h r

/-- Preserve the complete prefix, backing extent and all read-only bytes. -/
theorem frame (h : Scoped p s) {ns} (ran : runs native p s layout (.ok (ns, t))) :
    Framed layout s t :=
  Proofs.Machine.X86.SqliteVarint.frame h ran

/-- Even a previously uninitialized buffer can be written and immediately read back. -/
theorem roundtrip {x : UInt64} (h : Ready (.put x) s) (r : Represents s m) :
    ∃ t u, Threads (.seq (.call (.put x)) (.call .get)) s m [measured x, measured x] t u ∧
      Represents t u ∧ Framed layout s t ∧
      t.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → Short.byteAt? t (32 + i) = some (x.toNat / 256^i).toUInt8 :=
  Proofs.Machine.X86.SqliteVarint.roundtrip h r

/-- The initialized pair 80 00 consumes both bytes and stores the word zero. -/
theorem overlong (rep : Represents witness m) :
    ∃ t u, Reports .get witness m 2 t u ∧
      t.events.toList = [⟨.load, .buffer, 16, 1, 128⟩, ⟨.load, .buffer, 17, 1, 0⟩, ⟨.store, .result, 32, 8, 0⟩] ∧
      ∀ i, i < 8 → Short.byteAt? t (32 + i) = some 0 :=
  Proofs.Machine.X86.SqliteVarint.overlong rep

theorem pcode_equivalent : Equivalent translated :=
  Proofs.Machine.X86.SqliteVarint.pcode_equivalent

/-- Raw VEX and both checked translations and round trips at their named entries. -/
theorem bridge_equivalent :
    Equivalent (runs rawVex) ∧
    ∃ bs, bridges = .ok bs ∧ bs.length = 4 ∧ ∀ f ∈ bs, Equivalent (runs f) :=
  Proofs.Machine.X86.SqliteVarint.bridge_equivalent

/-- Entry point for isolated targets with a proved per-call comparison. -/
theorem lift_calls (f : Monotonicity.Machine Call)
    (step : ∀ c s, Ready c s → ∀ y, f c s layout y ↔ native c s layout y) :
    Equivalent (runs f) :=
  Proofs.Machine.X86.SqliteVarint.lift_calls f step

/-- Preservation and reflection of behavior inclusion at the same initial
states. Apply to pcode_equivalent, bridge_equivalent or an isolated target. -/
theorem order {target} (eq : Equivalent target) {d : Domain}
    (scope : ∀ s l, d s l → l = layout ∧ Scoped p s ∧ Scoped q s) :
    RefinesOn d (runs native p) (runs native q) ↔ RefinesOn d (target p) (target q) :=
  Proofs.Machine.X86.SqliteVarint.order eq scope

theorem common_order {target} (eq : Equivalent target) (hp : Supported p) (hq : Supported q) :
    RefinesOn common (runs native p) (runs native q) ↔ RefinesOn common (target p) (target q) :=
  order eq (fun _ _ h => ⟨h.1, (closed hp ⟨rfl, h.2⟩).1, (closed hq ⟨rfl, h.2⟩).1⟩)

/-- The counts agree on these two branches but the last stores differ. -/
theorem strict_choice (w : UInt64) :
    let a := runs native (mix w 128)
    let b := runs native (.choice (mix w 128) (mix w 129))
    RefinesOn common a b ∧ ¬ RefinesOn common b a :=
  Proofs.Machine.X86.SqliteVarint.strict_choice w

end Silmaril.X86.SqliteVarint
