module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Binding
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Paths
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Calls
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Programs
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Pair

/-! Results relative to the independent Sail x86 specialization in Snapshot.
No execution or agreement premise is needed within this boundary. -/

public section

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle

open Monotonicity
open Codec (State)
open Short (Call)

/-- Low canonical pointers and disjoint data, scratch and linkage spans. -/
theorem abi :
    layout.valid ∧ layout.rsp % 16 = 8 ∧ layout.scratch = 62 ∧
    layout.buffer + 9 ≤ layout.result ∧ layout.result + 8 ≤ layout.scratch ∧
    layout.rsp + 8 < 2^47 ∧ 4096 < 2^47 := by decide

/-- Match independently supplied code against both literal slices of each row. -/
theorem row_identity {code : List Nat} {pc : Nat} {rows : List Row}
    (ok : checks code pc rows) {r : Row} (hr : r ∈ rows) :
    r.window = (code.drop r.pc).take 15 ∧ r.fetch = (code.drop r.pc).take r.fetch.length :=
  Proofs.row_identity ok hr

/-- Any completed invocation binds the entire fixture and its selected rows. -/
theorem bound_to_rows {code : List Nat} {c : Call} {s : State} {r : UInt64 × State}
    (ran : invokeOn code c s = some r) :
    hexBytes hexText.toList = some code ∧ ∃ pc p lane,
      select c s = some (pc, p, lane) ∧ checks code pc p.rows :=
  Proofs.bound_to_rows ran

theorem changed_image {code : List Nat} (bad : code ≠ image) (c : Call) (s : State) :
    invokeOn code c s = none :=
  Proofs.changed_image bad

theorem fetch :
    checks image 192 put1.rows ∧ checks image 192 put2.rows ∧
    checks image 272 get1.rows ∧ checks image 272 get2.rows :=
  Proofs.fetch

set_option maxRecDepth 4096 in
theorem bounds :
    image.length = 784 ∧ put1.rows.length = 5 ∧ put2.rows.length = 12 ∧
    get1.rows.length = 8 ∧ get2.rows.length = 16 := by
  rw [image_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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

/-- A supplied lift is untrusted. Decode checks the whole syntax before
execution. This covers only the public put/get descriptors selected by lower. -/
theorem checked_candidate {raw out : List Codec.Instr} (accepted : Codec.decode raw = .ok out)
    {entry : Codec.Entry} {x : UInt64} (desc : lower c = .codec entry x)
    (h : Backing s) (hc : Input c s) :
    ∃ n t, invoke c s = some (n, t) ∧ ∀ fuel, limit c ≤ fuel →
      Codec.invokeChecked raw entry layout x s fuel = .ok (n, t) := by
  obtain ⟨n, t, ran, _, _, done⟩ := retirement h hc
  simp only [(Codec.decode_iff.mp accepted).1, desc] at done ⊢
  exact ⟨n, t, ran, fun fuel enough => (done fuel enough).1⟩

/-- Downstream entry point with independent byte and packet admission.
No execution property of the supplied candidate is a premise. -/
theorem checked_images {code : List Nat} (bytes : hexBytes hexText.toList = some code)
    {raw out : List Codec.Instr} (accepted : Codec.decode raw = .ok out)
    {entry : Codec.Entry} {x : UInt64} (desc : lower c = .codec entry x)
    (h : Backing s) (hc : Input c s) :
    ∃ n t, invokeOn code c s = some (n, t) ∧ ∀ fuel, limit c ≤ fuel →
      Codec.invokeChecked raw entry layout x s fuel = .ok (n, t) := by
  have same : code = image := (Option.some.inj (bytes.symm.trans parsed_fixture)).trans image_eq.symm
  rw [same]
  exact checked_candidate accepted desc h hc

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

theorem ready_inhabited : ready witness layout := Proofs.inhabited

/-- Recover the word in the result event and all eight bytes. No prior
initialization of the buffer, result or scratch bytes is required. -/
theorem roundtrip (x : UInt64) (hx : x.toNat < 16384) (s : State) (h : Backing s) :
    ∃ u, (∀ y, runs oracle (pair x) s layout y ↔ y = .ok ([measured x, measured x], u)) ∧
      u.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → Short.byteAt? u (32 + i) = some (x.toNat / 256^i).toUInt8 :=
  Proofs.roundtrip x hx s h

theorem strict_pair :
    let a := runs oracle (pair 128)
    let b := runs oracle (.choice (pair 128) (pair 129))
    RefinesOn ready a b ∧ ¬ RefinesOn ready b a :=
  Proofs.strict

end Silmaril.Machine.Ghidra.Varint.CodecOracle
