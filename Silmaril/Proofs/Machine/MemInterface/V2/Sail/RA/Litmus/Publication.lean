module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.MemoryModel.Tso.Litmus (zeroMem)

-- Acquire of the flag imports the data stamp, whatever the chosen
-- modification timestamps and regardless of their numerical order.
private theorem message_passing {s₁ s₂ s₃ s₄ : State Nat}
    (data : Step (initial zeroMem) (.store 0 0 [1]) s₁)
    (flag : Step s₁ (.store 0 1 [1]) s₂)
    (readFlag : Step s₂ (.load 1 1 [1]) s₃)
    (stale : Step s₃ (.load 1 0 [0]) s₄) : False := by
  have mem : finalMem s₃ 0 = some 1 := by
    rw [(load_frame readFlag).2, (store_frame flag (x := 0) (by decide)).2,
      (store_latest data (fun _ _ => le_rfl)).1]
    rfl
  have bound : s₃.latest 0 ≤ s₃.view 1 0 := by
    rw [(load_frame readFlag).1, (store_frame flag (x := 0) (by decide)).1]
    obtain ⟨src, _, reply, bounds⟩ := load_sources readFlag
    have imp := (bounds 1 (by decide)).2.2.2 0
    cases data with
    | store _ _ _ k _ _ _ =>
      cases flag with
      | store _ _ _ n _ _ _ =>
        have eq : src 1 = n := by
          by_contra ne
          by_cases h : src 1 = k
          · have kn : k ≠ n := h ▸ ne
            simp [readMem, atView, store, h, kn, entryByte] at reply
          · simp only [List.length_cons, List.length_nil, readMem, atView, store,
              Function.update_of_ne ne, Function.update_of_ne h, initial] at reply
            by_cases z : src 1 = 0 <;> simp [z, zeroMem] at reply
        simpa [released, eq, store, advance, initial, InSpan] using imp
  have reply := load_latest stale (fun x hx => by
    have : x = 0 := by simp [InSpan] at hx; omega
    simpa [this] using bound)
  simp [readMem, mem] at reply

theorem publication_forbidden (s : State Nat) :
    ¬ Execution Step (initial zeroMem) stalePublication s := by
  intro run
  cases run with
  | cons data rem =>
    cases rem with
    | cons flag rem =>
      cases rem with
      | cons readFlag rem =>
        cases rem with
        | cons stale _ => exact message_passing data flag readFlag stale

theorem tso_subset_sb (p : Silmaril.Semantics.While.PProgram Bool UInt8 X86FenceKind) :
    StoreBuffering.tsoOutcomes p ⊆ sbOutcomes p := by
  simpa only [StoreBuffering.tsoOutcomes, sbOutcomes, and_true] using
    tso_subset StoreBuffering.address zeroMem (fun _ _ => True)
      (fun es _ => es.flatMap StoreBuffering.loaded) p

-- A release on two bytes followed by ordered fences constrains a
-- single-byte read at the second address.
theorem fenced_stale_forbidden (s : State Nat) :
    ¬ Execution Step (initial zeroMem)
      [.store 0 0 [1, 2], .fence 0, .fence 1, .load 1 1 [0]] s := by
  intro run
  cases run with
  | @cons _ afterWrite _ _ _ write tail =>
    obtain ⟨mem, latest⟩ := store_latest write (fun _ _ => le_rfl)
    cases tail with
    | cons first tail =>
      cases first
      cases tail with
      | cons second tail =>
        cases second
        cases tail with
        | cons read _ =>
          have reply := load_latest read (fun x hx => by
            have inWrite : InSpan 0 2 x := by
              simp [InSpan] at hx ⊢
              omega
            have le := latest x inWrite
            simp only [fence, Function.update_self, join]
            exact (le.trans (Nat.le_max_left ..)).trans (Nat.le_max_right ..))
          change readMem (finalMem afterWrite) 1 1 = some [0] at reply
          rw [mem] at reply
          cases reply

-- One source is a locally forwarded byte, the other a byte of a
-- two-byte store. Modification order reverses issue order on byte 0.
theorem mixed_forwarding :
    ∃ s : State Nat, Execution Step (initial zeroMem)
      [.store 0 0 [1], .store 1 0 [2, 3], .load 0 0 [1, 3]] s ∧
      finalMem s 0 = some 1 ∧ finalMem s 1 = some 3 := by
  let a := store (initial zeroMem) 0 0 [1] 2
  let b := store a 1 0 [2, 3] 1
  let src : View := fun x => if x = 0 then 2 else 1
  have st₁ : Step (initial zeroMem) (.store 0 0 [1]) a :=
    .store _ _ _ _ _ (by decide) rfl (fun _ _ => by change 0 < 2; decide)
  have st₂ : Step a (.store 1 0 [2, 3]) b :=
    .store _ _ _ _ _ (by decide) rfl (fun _ _ => Nat.zero_lt_one)
  have rd : Step b (.load 0 0 [1, 3]) (load b 0 0 [1, 3] src) := by
    refine .load _ _ _ _ _ rfl ?_
    intro x hx
    have : x = 0 ∨ x = 1 := by simp [InSpan] at hx; omega
    rcases this with rfl | rfl <;> exact ⟨le_rfl, le_rfl⟩
  exact ⟨_, .cons st₁ (.cons st₂ (.cons rd (.nil _))), rfl, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Proofs
