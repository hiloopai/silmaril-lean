module

public import Silmaril.Machine.Ghidra.Oracle.Defs
public import Silmaril.Machine.Ghidra.Oracle.Packets
import Silmaril.Machine.Ghidra.Oracle.Run

public section

namespace Silmaril.Machine.Ghidra.Oracle

/-- The independently pinned bytes and row obligations are kernel checked. -/
theorem certified : Certificate image summary := Proofs.checked

/-- Any proof-checked witness has exactly the pinned bytes and projected steps. -/
theorem certificate_unique {b : List UInt8} {f : Registers → Option Row} (c : Certificate b f) :
    b = image ∧ f = summary :=
  ⟨c.imageEq.trans certified.imageEq.symm, Proofs.unique c⟩

/-- Actual return from the extracted machine, including caller linkage.
The external Sail-to-table boundary is documented in the oracle tool. -/
theorem retired (mem : Memory) (target fuel : Nat) (h : Linked mem target)
    (enough : 32 ≤ fuel) (x ax : UInt64) (zf : Bool) :
    invoke image mem fuel x ax zf =
      .ok ⟨target, 16, 0, Varint.groups 10 x.toNat, true⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 32 := ⟨fuel - 32, by omega⟩
  simpa [invoke, certified.imageEq] using Proofs.retired mem target n h x ax zf

/-- Success cannot be undone by adding fuel, even below the uniform budget. -/
theorem fuel_stable (mem : Memory) (fuel extra : Nat) (s t : Registers)
    (success : execute mem fuel s = .ok t) : execute mem (extra + fuel) s = .ok t :=
  Proofs.stable mem fuel extra s t success

/-- A readable slot returning to address 4660, independently of any input. -/
theorem linked_exists : ∃ m, Linked m 0x1234 :=
  ⟨fun i => some (if i = 8 then 0x34 else if i = 9 then 0x12 else 0), rfl, by decide⟩

/-- The abstract linkage condition forces the exact eight input bytes used
by the symbolic specialization. -/
theorem linked_byte (mem : Memory) (target : Nat) (h : Linked mem target) (i : Fin 8) :
    ∃ b, mem (8 + i.val) = some b ∧ b.toNat = target / 256^i.val % 256 := by
  have addr : ∀ j : Fin 8, stack[j.val]'j.isLt = 8 + j.val := by decide
  simpa only [addr] using Proofs.bytes mem stack target h.1 i.val i.isLt

/-- Complete p-code and byte coverage, independent of lift accuracy. -/
theorem accepted : Accepts image Varint.code :=
  ⟨certified.imageEq, rfl, rfl⟩

private theorem observed (mem : Memory) (target : Nat) (x : UInt64) :
    observe mem ⟨target, 16, 0, Varint.groups 10 x.toNat, true⟩ = (Varint.measured x, mem) := by
  have small : Varint.groups 10 x.toNat < 2^32 := Nat.lt_of_le_of_lt (Proofs.groups_le ..) (by decide)
  simp [Varint.measured, observe, Nat.mod_eq_of_lt small]

/-- A proposer can submit bytes and packets. Only kernel-checked instances
of the frozen translation are admitted. -/
theorem candidate_sound (bytes : List UInt8) (p : List Varint.Instr) (valid : Accepts bytes p)
    (mem : Memory) (target fuel : Nat) (h : Linked mem target) (enough : 32 ≤ fuel)
    (x ax : UInt64) (zf : Bool) :
    ∃ t, invoke bytes mem fuel x ax zf = .ok t ∧ runCandidate p x mem = .ok (observe mem t) := by
  rw [valid.1.trans accepted.1.symm, valid.2.1.trans accepted.2.1.symm]
  refine ⟨_, retired mem target fuel h enough x ax zf, ?_⟩
  rw [observed]; exact Varint.length_eq x mem

/-- Both machines terminate and agree on unsigned EAX and the data map. -/
theorem sound (mem : Memory) (target fuel : Nat) (h : Linked mem target)
    (enough : 32 ≤ fuel) (x ax : UInt64) (zf : Bool) :
    ∃ t, invoke image mem fuel x ax zf = .ok t ∧
      Varint.runLength x mem = .ok (observe mem t) :=
  candidate_sound image Varint.code accepted mem target fuel h enough x ax zf

/-- Compare the raw p-code machine at any sufficient budget, even when
its incoming scratch registers differ. RIP and RSP remain source-only. -/
theorem registers_agree (mem : Memory) (target f g : Nat) (h : Linked mem target)
    (hf : 32 ≤ f) (hg : Varint.budget ≤ g) (x ax : UInt64) (zf : Bool)
    (r : Varint.Regs) (input : r.rdi = x.toNat) :
    ∃ s t, invoke image mem f x ax zf = .ok s ∧ Varint.execute Varint.code g 0 r = .ok t ∧
      s.di = t.rdi ∧ s.ax = t.rax := by
  obtain ⟨t, ran, di, v⟩ := Varint.finished r (input ▸ x.toNat_lt) g hg
  rw [input] at v
  exact ⟨_, t, retired mem target f h hf x ax zf, ran, di.symm, v.symm⟩

/-- Successful input/output pairs on an input domain. Totality is supplied
separately by `sound`. -/
@[expose] def Source (domain : UInt64 → Prop) (mem : Memory) (fuel : Nat) (ax : UInt64) (zf : Bool)
    (x : UInt64) (y : UInt64 × Memory) : Prop :=
  domain x ∧ ∃ t, invoke image mem fuel x ax zf = .ok t ∧ observe mem t = y

@[expose] def Target (domain : UInt64 → Prop) (mem : Memory) (x : UInt64) (y : UInt64 × Memory) : Prop :=
  domain x ∧ Varint.runLength x mem = .ok y

/-- Both directions of behavior inclusion at the function boundary. -/
theorem same_behaviors (domain : UInt64 → Prop) (mem : Memory) (target fuel : Nat)
    (h : Linked mem target) (enough : 32 ≤ fuel) (ax : UInt64) (zf : Bool)
    (x : UInt64) (y : UInt64 × Memory) :
    Source domain mem fuel ax zf x y ↔ Target domain mem x y := by
  obtain ⟨t, src, tgt⟩ := sound mem target fuel h enough x ax zf
  simp [Source, Target, src, tgt]

/-- Enlarging the input set preserves all successful translated pairs. -/
theorem domain_mono (d e : UInt64 → Prop) (sub : ∀ x, d x → e x)
    (mem : Memory) (x : UInt64) (y : UInt64 × Memory) :
    Target d mem x y → Target e mem x y :=
  fun h => ⟨sub x h.1, h.2⟩

/-- Coverage persists when the translated input domain grows. -/
theorem translation_mono (d e : UInt64 → Prop) (sub : ∀ x, d x → e x)
    (mem : Memory) (target fuel : Nat) (h : Linked mem target) (enough : 32 ≤ fuel)
    (ax : UInt64) (zf : Bool) (x : UInt64) (y : UInt64 × Memory) :
    Source d mem fuel ax zf x y → Target e mem x y :=
  fun src => domain_mono d e sub mem x y ((same_behaviors d mem target fuel h enough ax zf x y).mp src)

/-- Numerical monotonicity of the common result in the unsigned input. -/
theorem length_mono (x y : UInt64) (h : x.toNat ≤ y.toNat) :
    (Varint.measured x).toNat ≤ (Varint.measured y).toNat :=
  Proofs.count_mono x y h

end Silmaril.Machine.Ghidra.Oracle
