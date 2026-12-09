module

public import Silmaril.Machine.BPF.Classic.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Classic

open Silmaril.Machine.BPF.Classic

private theorem readBE_bounds {e : Env} {v : Word} (n : Nat) (i : Int) (acc : Word)
    (hn : n > 0) (h : readBE e i acc n = some v) :
    -(e.headroom.size : Int) ≤ i ∧ i + n ≤ e.packet.size := by
  induction n generalizing i acc with
  | zero => omega
  | succ n ih =>
    simp only [readBE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, rest⟩ := h
    have current : -(e.headroom.size : Int) ≤ i ∧ i < e.packet.size := by
      unfold byteAt at hb
      split at hb
      · have := (Array.getElem?_eq_some_iff.mp hb).1
        omega
      · split at hb
        · omega
        · contradiction
    by_cases hz : n = 0
    · omega
    · have := ih _ _ (by omega) rest
      omega

theorem packetLoad_bounds {e : Env} {size : Silmaril.Machine.BPF.ISA.SmallSize} {k v : Word}
    (h : packetLoad e size k = .ok v) :
    ∃ i, resolveOffset e k = some i ∧
      -(e.headroom.size : Int) ≤ i ∧ i + width size ≤ e.packet.size := by
  unfold packetLoad at h
  split at h
  · rename_i value hv
    obtain ⟨i, hi, read⟩ := Option.bind_eq_some_iff.mp hv
    exact ⟨i, hi, readBE_bounds _ _ _ (by cases size <;> decide) read⟩
  · contradiction

end Silmaril.Proofs.Machine.BPF.Classic
