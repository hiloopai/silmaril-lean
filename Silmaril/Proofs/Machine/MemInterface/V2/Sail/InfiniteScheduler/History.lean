module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Rounds

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {k : Nat → Tick}
variable {s : Nat → Protocol.RAState Nat}

private theorem survives {s v : Protocol.RAState Nat} {a : Action Nat} {t : Nat} {msg : RA.Message}
    (st : Protocol.RAStep s a v) (old : s.bytes.history t = some msg) : v.bytes.history t = some msg := by
  cases st with
  | sync i op =>
    cases (op.edge i).2 <;> exact old
  | mem go =>
    cases go with
    | store i a bs stamp _ fresh _ =>
      have ne : t ≠ stamp := by intro eq; rw [eq, fresh] at old; contradiction
      simp [RA.store, ne, old]
    | load | fence => exact old

theorem history_persists (h : Follows Protocol.RAStep k s) {i j t : Nat} {msg : RA.Message}
    (le : i ≤ j) (old : (s i).bytes.history t = some msg) : (s j).bytes.history t = some msg := by
  induction j, le using Nat.le_induction with
  | base => exact old
  | succ j _ ih =>
    have step := h j
    cases eq : k j <;> rw [eq] at step
    · rw [show s (j + 1) = s j from step]; exact ih
    · exact survives step ih
    · exact step.elim

private theorem new_store {s v : Protocol.RAState Nat} {t x : Nat} {bs : List Byte}
    (st : Protocol.RAStep s (.mem (.store t x bs)) v) :
    ∃ j msg, 0 < j ∧ s.bytes.history j = none ∧ v.bytes.history j = some msg := by
  cases st with
  | mem go =>
    cases go with
    | store _ _ _ stamp pos fresh _ =>
      refine ⟨stamp, ⟨entryByte x bs, RA.advance (s.bytes.view t) x bs stamp⟩, pos, fresh, ?_⟩
      simp [RA.store]

theorem store_stamps (h : Follows Protocol.RAStep k s) (atStore : Nat → Nat) (mono : StrictMono atStore)
    (stores : ∀ r, ∃ t x bs, k (atStore r) = .effect t (.mem (.store t x bs))) :
    ∃ stamp : Nat → Nat, Function.Injective stamp ∧
      ∀ r, ∃ msg, 0 < stamp r ∧ (s (atStore r)).bytes.history (stamp r) = none ∧
        ∀ j, atStore r < j → (s j).bytes.history (stamp r) = some msg := by
  have build (r : Nat) :
      ∃ u msg, 0 < u ∧ (s (atStore r)).bytes.history u = none ∧
        ∀ j, atStore r < j → (s j).bytes.history u = some msg := by
    obtain ⟨t, x, bs, eq⟩ := stores r
    have st := h (atStore r)
    rw [eq] at st
    obtain ⟨u, msg, pos, fresh, written⟩ := new_store st
    exact ⟨u, msg, pos, fresh, fun j lt => history_persists h lt written⟩
  let stamp r := (build r).choose
  have unique (a b : Nat) (lt : a < b) : stamp a ≠ stamp b := by
    intro eq
    obtain ⟨_, _, _, persist⟩ := (build a).choose_spec
    obtain ⟨_, _, fresh, _⟩ := (build b).choose_spec
    have old := persist (atStore b) (mono lt)
    unfold stamp at eq
    rw [eq, fresh] at old
    contradiction
  refine ⟨stamp, ?_, fun r => (build r).choose_spec⟩
  intro a b eq
  rcases lt_trichotomy a b with lt | same | gt
  · exact (unique a b lt eq).elim
  · exact same
  · exact (unique b a gt eq.symm).elim

theorem workers_stamps (h : Follows Protocol.RAStep alternating s) :
    ∃ stamp : Nat → Nat, Function.Injective stamp ∧
      ∀ r, ∃ msg, 0 < stamp r ∧ (s (3*r + 1)).bytes.history (stamp r) = none ∧
        ∀ j, 3*r + 1 < j → (s j).bytes.history (stamp r) = some msg := by
  apply store_stamps h (fun r => 3*r + 1) (by intro i j lt; dsimp; omega)
  intro r
  unfold alternating
  rw [show (3*r + 1) % 3 = 1 by omega]
  exact ⟨_, _, _, rfl⟩

theorem drained_cut {buf : XState Nat} {o : MixedScheduler.Rights} (empty : ∀ t, buf.buffer t = []) :
    MixedScheduler.overlay o buf = buf.memory := by
  funext x
  unfold MixedScheduler.overlay
  split
  · simp [viewMem, empty, readBufByte]
  · rfl

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
