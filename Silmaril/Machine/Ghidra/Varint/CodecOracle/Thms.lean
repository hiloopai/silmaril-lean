module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Paths
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Calls
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Programs

/-! Results relative to the independent Sail x86 specialization in Snapshot.
No execution or agreement premise is needed within this boundary. -/

public section

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle

open Monotonicity
open Codec (State)
open Short (Call)

theorem fetch :
    checks image 192 put1.rows ∧ checks image 192 put2.rows ∧
    checks image 272 get1.rows ∧ checks image 272 get2.rows :=
  Proofs.fetch

set_option maxRecDepth 4096 in
theorem bounds :
    image.length = 784 ∧ put1.rows.length = 5 ∧ put2.rows.length = 12 ∧
    get1.rows.length = 8 ∧ get2.rows.length = 16 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every RET reads exactly the eight little-endian slot bytes. -/
theorem linkage (v : Nat) :
    groups (put1.rows.drop 4) v = [pop] ∧ groups (put2.rows.drop 11) v = [pop] ∧
    groups (get1.rows.drop 7) v = [pop] ∧ groups (get2.rows.drop 15) v = [pop] :=
  Proofs.slot v

/-- These are *all* ordinary accesses before the pop, in retirement order. -/
theorem put_one (v : Nat) (h : v < 128) :
    groups put1.rows.dropLast v = [[⟨.write, 16, v⟩]] :=
  Proofs.put_one v h

theorem put_two (v : Nat) (_large : 128 ≤ v) (h : v < 16384) :
    groups put2.rows.dropLast v =
      [[⟨.write, 17, v % 128⟩], [⟨.write, 16, 128 + v / 128⟩]] :=
  Proofs.put_two v h

theorem get_one (v : Nat) (h : v < 128) :
    groups get1.rows.dropLast v = [[⟨.read, 16, v⟩], scatter .write 32 8 v] :=
  Proofs.get_one v h

theorem get_two (v : Nat) (h : v < 16384) :
    groups get2.rows.dropLast v =
      [[⟨.read, 16, 128 + v / 128⟩], [⟨.read, 17, v % 128⟩], scatter .write 32 8 v] :=
  Proofs.get_two v h

variable {c : Call} {s t : State} {p q : Program Call}

/-- The extracted source completes. The candidate p-code completes with the
same whole reply at every sufficient budget. The slot and get domain persist. -/
theorem retirement (h : Backing s) (hc : Input c s) :
    ∃ n t, invoke c s = some (n, t) ∧ Backing t ∧ Input .get t ∧
      ∀ fuel, limit c ≤ fuel → Finishes (lower c) s layout fuel (.ok (n, t)) := by
  obtain ⟨n, t, ran, eq, ht, inp⟩ := Proofs.calls h hc
  have done := terminates (p := .call c) (Proofs.allowed h hc)
  exact ⟨n, t, ran, ht, inp, fun fuel enough => eq ▸ done fuel enough⟩

/-- All possible completed candidate executions, including smaller budgets. -/
theorem call_iff (h : Backing s) (hc : Input c s) (r : Reply) :
    oracle c s layout r ↔ pcode (lower c) s layout r :=
  Proofs.call_iff h hc r

theorem admitted (h : Scoped p s) : Admitted p s layout := Proofs.admitted h

theorem runs_iff (h : Scoped p s) (y : Outcome) :
    runs oracle p s layout y ↔ translated p s layout y :=
  Proofs.runs_iff h y

theorem completed (h : Scoped p s) : ∃ ns t, runs oracle p s layout (.ok (ns, t)) := by
  obtain ⟨y, hy⟩ := translated_nonempty (admitted h)
  obtain ⟨ns, t, rfl⟩ := Proofs.success h ((runs_iff h y).mpr hy)
  exact ⟨ns, t, (runs_iff h _).mpr hy⟩

theorem frame (h : Scoped p s) {ns : List UInt64} (ran : runs oracle p s layout (.ok (ns, t))) :
    Framed layout s t :=
  translated_frame (admitted h) ((runs_iff h _).mp ran)

theorem ready_scoped (hp : ShortProgram p) (hs : ready s layout) : Scoped p s :=
  (Proofs.invariant p hp hs).1

theorem put_first {x : UInt64} (hx : x.toNat < 16384) (hq : ShortProgram q) (hs : Backing s) :
    Scoped (.seq (.call (.put x)) q) s :=
  Proofs.put_first hx hq hs

theorem order {d : Domain} (h : ∀ s l, d s l → l = layout ∧ Scoped p s ∧ Scoped q s) :
    RefinesOn d (runs oracle p) (runs oracle q) ↔ RefinesOn d (translated p) (translated q) :=
  Proofs.order h

/-- Preserve and reflect relative refinement on an inhabited common domain. -/
theorem short_order (hp : ShortProgram p) (hq : ShortProgram q) :
    RefinesOn ready (runs oracle p) (runs oracle q) ↔
      RefinesOn ready (translated p) (translated q) :=
  order (fun _ _ h => ⟨h.1, ready_scoped hp ⟨rfl, h.2⟩, ready_scoped hq ⟨rfl, h.2⟩⟩)

end Silmaril.Machine.Ghidra.Varint.CodecOracle
