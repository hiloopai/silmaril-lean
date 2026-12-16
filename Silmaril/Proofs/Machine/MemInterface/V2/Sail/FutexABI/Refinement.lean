module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Encoding

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs

open Futex (Addr)
open Silmaril.X86.MemoryModel.Tso (Mem readMem)

theorem differs_iff (m : Mem) (a : Addr) (v : Reg) :
    (∃ bs, readMem m a.val 4 = some bs ∧ bs ≠ lowBytes v) ↔
    (∃ y, Futex.readWord m a = some y ∧ y ≠ v.setWidth 32) := by
  have hm := matches_iff m a v
  have hn := missing_iff m a
  cases hx : readMem m a.val 4 <;> cases hy : Futex.readWord m a <;>
    simp_all

variable {K T S : Type} [DecidableEq T]

theorem selection_of_wakes {waiting : T → Prop} {w : Futex.Slots T} {a : Addr} {n : Nat}
    {ws : List T} (slots : ∀ u, waiting u ↔ w u = .pending a)
    (pick : ws.Nodup ∧ ws.length ≤ n ∧ ∀ u ∈ ws, waiting u)
    (full : ws.length = n ∨ ∀ u, waiting u → u ∈ ws) :
    Futex.Selection w a n ws.toFinset ∧ ws.toFinset.card = ws.length := by
  have size := List.toFinset_card_of_nodup pick.1
  refine ⟨⟨?_, ?_, ?_⟩, size⟩
  · intro u hu
    exact (slots u).mp (pick.2.2 u (List.mem_toFinset.mp hu))
  · exact size.trans_le pick.2.1
  · simpa only [size, List.mem_toFinset, ← slots] using full

variable {mode : Mode} {key : Addr → Option K} {m : Mem} {w w' : Futex.Slots T}
variable {t : T} {d : Cmd} {v : Option Reg} {e : Futex.Event T}

theorem step_sound (keys : KeyUnique key) (h : Step mode key m w t d v e w') :
    ∃ c r, Translates mode d v c r ∧ Futex.Observes t c r e ∧ Futex.Step m w e w' := by
  cases h with
  | mismatch h idle live read ne =>
    exact ⟨_, _, .mismatch h, .wait .., idle, (differs_iff ..).mp ⟨_, read, ne⟩, rfl⟩
  | park h idle live read =>
    exact ⟨_, _, .park h, .wait .., idle, (matches_iff ..).mp read, rfl⟩
  | @wake nr xs a n k h idle live ws pick full =>
    have slots (u) : Queued key w k u ↔ w u = .pending a := by
      constructor
      · rintro ⟨b, hb, hk⟩
        rw [keys hk live] at hb
        exact hb
      · exact fun hu => ⟨a, hu, live⟩
    obtain ⟨sel, size⟩ := selection_of_wakes slots pick full
    exact ⟨_, _, .wake h _, .wake .., idle, _, sel, size.symm, rfl⟩
  | selected h => exact ⟨_, _, .resume (.inl rfl), .resume .., h, rfl⟩
  | spurious h => exact ⟨_, _, .resume (.inl rfl), .resume .., h, rfl⟩
  | interrupted h => exact ⟨_, _, .resume (.inr rfl), .resume .., h, rfl⟩

theorem handler_sound {shared : S → Mem} {x y : S × Futex.Slots T}
    (keys : KeyUnique key) (h : handler mode key shared t d v e x y) :
    ∃ c r, Translates mode d v c r ∧ Futex.handler shared t c r e x y := by
  obtain ⟨c, r, tr, obs, hs⟩ := step_sound keys h.1
  exact ⟨c, r, tr, obs, hs, h.2⟩

theorem wake_result {a : Addr} {n k : Nat} (h : Step mode key m w t d v (.wake t a n k) w') :
    k ≤ n ∧ n < 2^31 ∧ v = some (BitVec.ofNat 64 k) ∧ (BitVec.ofNat 64 k).toInt = k := by
  cases h with
  | wake hd _ _ ws pick _ =>
    obtain ⟨_, _, _, _, _, _, hn⟩ := (decode_iff ..).mp hd
    refine ⟨pick.2.1, hn, rfl, ?_⟩
    have hk : ws.length < 2^31 := lt_of_le_of_lt pick.2.1 hn
    simp only [BitVec.toInt, BitVec.toNat_ofNat]
    split <;> omega

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs
