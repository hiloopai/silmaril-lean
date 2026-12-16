module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Outcomes

/-! # Each action changes a component of the snapshot on the chosen input -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Refill.Scene

open Ref SSA.Std Nom SepAlg HavocIndependence
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  (b : Scene 𝔸) (n : Size) (a : Instruction)

def target (E : World 𝔸) : State 𝔸 :=
  match a with
  | .choice => (E, ⟨b.foot n, { key := b.k, chosen := true }⟩)
  | .write => (E, ⟨(b.foot n).set b.k (.num 1), { key := b.k }⟩)
  | .free => (E, ⟨b.foot n, ({ key := b.k } : Record 𝔸).pop {b.k}⟩)

theorem step {E : World 𝔸} (k : b.world.Grows E) :
    Reaches (b.call a) (b.start n a) (b.target n a E) := by
  have e : (model 𝔸).val y b.env = b.k := by simp [y, Model.val, Model.var, env]
  cases a
  · exact ⟨true, Sum.inl (), rfl, k, ∅, World.empty, ⟨rfl, rfl, rfl⟩, rfl⟩
  · simp only [call, Instruction.code, Instruction.arg, val_pair, val_numT, e]
    exact ⟨false, (), rfl, k, ∅, World.empty, ⟨rfl, by simp [start, body], (set_set ..).symm⟩, rfl⟩
  · simp only [call, Instruction.code, Instruction.arg, e]
    exact ⟨false, (), rfl, k, ∅, World.empty,
      ⟨rfl, by simp [start, body], (Heap.erase_set (b.freshKey n) _).symm⟩, rfl⟩

def peek (s : State 𝔸) := s.2.log.snap s.2.heap

theorem different (E : World 𝔸) : peek (b.start n a) ≠ peek (b.target n a E) := by
  have e : (b.foot n).val b.k = none := by
    by_contra h
    exact b.freshKey n (((b.foot n).hdom _).mpr h)
  cases a <;> simp [peek, start, target, body, Record.snap, Record.pop, Heap.set_val, e]

theorem later : ∃ t, Reaches (seq (b.call a) (fun _ => b.reset n)) (b.start n a) t ∧
    b.read n t.2.log ≠ some (peek (b.start n a)) := by
  obtain ⟨E, i⟩ := b.world.next
  let u := b.target n a E
  have k : u.1.Knows u.2.heap := by
    cases a
    · exact (b.knowsFoot n).up i
    · exact (known_set (b.knowsFoot n) b.hk (by simp [World.Knows, Val.supp_num])).up i
    · exact (b.knowsFoot n).up i
  have r : ∃ w, Join (b.foot n) w u.2.heap := by
    cases a
    · exact ⟨_, join_emp _⟩
    · exact ⟨_, Heap.join_single (b.freshKey n) _⟩
    · exact ⟨_, join_emp _⟩
  obtain ⟨d, x, j⟩ := b.step n a i
  obtain ⟨t, h⟩ := b.reset_exists n k r
  have eq := (b.reset_out n h (by cases a <;> rfl)).2
  have f : u.2.log.first = none := by cases a <;> rfl
  have l : b.read n t.2.log = some (peek u) := by
    rw [eq, f]
    cases n <;> rfl
  exact ⟨t, (reaches_seq ..).mpr ⟨u, d, x, j, h⟩, fun m =>
    b.different n a E (Option.some.inj (m.symm.trans l))⟩

end SSA.HeapTest.Refill.Scene
