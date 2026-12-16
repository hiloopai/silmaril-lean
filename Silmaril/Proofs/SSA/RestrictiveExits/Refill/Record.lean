module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Barrier

/-! # Remembering the point of a refill

Snapshots observe choice and the value of one continuously held key.
A stack per key makes temporary acquisitions invisible upon release.
The first saturated pair refill also leaves a permanent snapshot.
-/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg

abbrev Snapshot (𝔸 : Type) := Bool × Option (Val 𝔸)

structure Record (𝔸 : Type) where
  key : 𝔸
  chosen : Bool := false
  first : Option (Snapshot 𝔸) := none
  stack : 𝔸 → List (Option (Snapshot 𝔸)) := fun _ => []

namespace Record

variable {𝔸 : Type} [DecidableEq 𝔸] (m : Record 𝔸) {v w h : Heap 𝔸}
  (B C : Finset 𝔸) (u t : Option (Snapshot 𝔸))

def snap (w : Heap 𝔸) : Snapshot 𝔸 :=
  (m.chosen, if (m.stack m.key).isEmpty then w.val m.key else none)

def tick := { m with chosen := true }

def push := { m with stack := fun x => if x ∈ B then u :: m.stack x else m.stack x }

def pop := { m with stack := fun x => if x ∈ B then (m.stack x).tail else m.stack x }

noncomputable def note (w : Heap 𝔸) (p : Prop) : Record 𝔸 := by
  classical
  exact { m with first := if p then m.first.orElse (fun _ => some (m.snap w)) else m.first }

noncomputable def add (B : Finset 𝔸) (w : Heap 𝔸) (p q : Prop) : Record 𝔸 := by
  classical
  exact (m.note w p).push B (if q then some (m.snap w) else none)

theorem pop_push : (m.push B u).pop B = m := by
  simp only [push, pop]
  congr 1
  funext x
  split <;> rfl

theorem pops : (m.pop B).pop C = (m.pop C).pop B := by
  simp only [pop]
  congr 1
  funext x
  split <;> split <;> rfl

theorem pushes (n : Disjoint B C) : (m.push B u).push C t = (m.push C t).push B u := by
  simp only [push]
  congr 1
  funext x
  by_cases a : x ∈ B
  · simp [a, Finset.disjoint_left.mp n a]
  · simp [a]

theorem exchange (n : Disjoint B C) : (m.push B u).pop C = (m.pop C).push B u := by
  simp only [push, pop]
  congr 1
  funext x
  by_cases a : x ∈ B
  · simp [a, Finset.disjoint_left.mp n a]
  · simp [a]

omit [DecidableEq 𝔸] in
theorem quiet (p : Prop) (np : ¬ p) : m.note w p = m := by simp [note, np]

omit [DecidableEq 𝔸] in
theorem notes (p q : Prop) : (m.note w p).note w q = m.note w (p ∨ q) := by
  classical
  simp only [note, snap]
  by_cases i : p <;> by_cases j : q <;> simp [i, j]

theorem pop_add (p q : Prop) : (m.add B w p q).pop B = m.note w p := by
  rw [add, pop_push]

theorem snap_push (j : Join v w h) : (m.push v.dom u).snap h = m.snap w := by
  by_cases e : m.key ∈ v.dom
  · have a : w.val m.key = none := by
      by_contra k
      exact Heap.not_mem_right j e ((w.hdom _).mpr k)
    simp [push, snap, e, a]
  have a : h.val m.key = w.val m.key := by
    cases f : w.val m.key with
    | some z => exact Heap.join_val (join_comm j) f
    | none =>
      by_contra k
      have r := (h.hdom _).mpr k
      rw [Heap.join_dom j, Finset.mem_union] at r
      exact r.elim e (fun t => (w.hdom _).mp t f)
  simp [snap, push, e, a]

theorem note_push (j : Join v w h) (p : Prop) :
    (m.push v.dom u).note h p = (m.note w p).push v.dom u := by
  classical
  unfold note
  rw [snap_push _ _ j]
  rfl

theorem adds {v' h' : Heap 𝔸} (j : Join v w h) (k : Join v' w h')
    (d : Disjoint v.dom v'.dom) (p q r s : Prop) :
    (m.add v.dom w p q).add v'.dom h r s = (m.add v'.dom w r s).add v.dom h' p q := by
  classical
  simp only [add, snap_push _ _ j, snap_push _ _ k, note_push _ _ j, note_push _ _ k,
    notes, show r ∨ p ↔ p ∨ r from or_comm]
  exact pushes _ _ _ _ _ d

theorem absorb (p q r : Prop) (i : p → q) :
    (m.note w p).add B w q r = m.add B w q r := by
  classical
  unfold add
  rw [notes, or_iff_right_of_imp i]
  rfl

end Record
end SSA.HeapTest.Refill
