module

public import Silmaril.SSA.RoundDisclosure.Chain.Defs
import Silmaril.SSA.RoundNames.Repair.Thms

namespace SSA.Pool.RoundDisclosure.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {T U : Tbl A (Heap A) F}
  {r g g' : Part A (Heap A) F} {w : A} {keys : Set (Slot A)} {i : Slot A}

-- Removing a heap-free token commutes with a change of heap values.
private theorem split {p key : Part A (Heap A) F} (j : Join p key g) (empty : key.1 = emp)
    (h : SameLayout g g') : ∃ p', SameLayout p p' ∧ Join p' key g' := by
  have eq : g.1 = p.1 := join_func (empty ▸ j.1) (join_emp _)
  refine ⟨(g'.1, p.2), ⟨h.1.trans (congrArg Heap.dom eq), rfl⟩, ?_, ?_⟩
  · rw [empty]; exact join_emp _
  · rw [h.2]; exact j.2

private theorem erase (h : Patch sem w keys T U) (a : A) : Patch sem w keys (T.thDel a) (U.thDel a) := by
  refine ⟨h.locks, fun b => ?_⟩
  by_cases eq : b = a
  · left; simp [Tbl.thDel, eq]
  · simpa [Tbl.thDel, eq] using h.threads b

private theorem mark (h : Patch sem w keys T U) (a : A) (R : F) :
    Patch sem w keys (T.lkIns a (R, .held)) (U.lkIns a (R, .held)) := by
  refine ⟨fun b => ?_, h.threads⟩
  by_cases eq : b = a
  · left; simp [Tbl.lkIns, eq]
  · simpa [Tbl.lkIns, eq] using h.locks b

-- Even a changed intermediate payload leaves the next token available.
private theorem take {port : Port} {a : A} {T' u}
    (act : TAct sem T g (port.take a r) T' u) (edit : Patch sem w keys T U) (shape : SameLayout g g') :
    ∃ s V v, TAct sem U g' (port.take a s) V v ∧ Patch sem w keys T' V ∧ SameLayout u v ∧
      SameLayout r s ∧ (site port a ∉ keys → s = r) := by
  cases port with
  | thread =>
    obtain ⟨Q, _, j, here, add, rfl⟩ := act.join_inv
    have entry : ∃ s, U.th.val a = some (Q, .stopped s) ∧ SameLayout r s ∧ (Slot.ent a ∉ keys → s = r) := by
      rcases edit.threads a with eq | ⟨_, _, s, old, new, key, _, layout, _⟩
      · exact ⟨r, eq.trans here, ⟨rfl, rfl⟩, fun _ => rfl⟩
      · rw [here] at old
        cases old
        exact ⟨s, new, layout, fun off => (off key).elim⟩
    obtain ⟨s, get, layout, same⟩ := entry
    obtain ⟨_, rest, key⟩ := split j rfl shape
    obtain ⟨v, finish, next⟩ := join_layout rest layout add
    exact ⟨s, _, v, .join a Q s key get finish, erase edit a, next, layout, same⟩
  | lock =>
    obtain ⟨cl, _, _, free, j, here, flip, add, rfl⟩ := act.acquire_inv
    have entry : ∃ s, U.lk.val a = some (cl.fml, .free s) ∧ SameLayout r s ∧ (Slot.lock a ∉ keys → s = r) := by
      rcases edit.locks a with eq | ⟨_, _, s, old, new, key, _, layout, _⟩
      · exact ⟨r, eq.trans here, ⟨rfl, rfl⟩, fun _ => rfl⟩
      · rw [here] at old
        cases old
        exact ⟨s, new, layout, fun off => (off key).elim⟩
    obtain ⟨s, get, layout, same⟩ := entry
    obtain ⟨_, rest, key⟩ := split j rfl shape
    obtain ⟨_, hold, held⟩ := join_layout rest (q' := cell (Heap A) a (cl.setHeld true)) ⟨rfl, rfl⟩ flip
    obtain ⟨v, finish, next⟩ := join_layout held layout add
    exact ⟨s, _, v, .acquire a cl s free key get hold finish, mark edit a _, next, layout, same⟩

public theorem transport (h : Takes sem T g i r) (edit : Patch sem w keys T U) (frame : SameLayout g g') :
    ∃ s, Takes sem U g' i s ∧ SameLayout r s ∧ (i ∉ keys → s = r) := by
  induction h generalizing U g' with
  | last port act =>
    obtain ⟨s, _, _, step, _, _, shape, same⟩ := take act edit frame
    exact ⟨s, .last port step, shape, same⟩
  | more port act _ ih =>
    obtain ⟨_, _, _, step, edit', frame', _⟩ := take act edit frame
    obtain ⟨s, read, shape, same⟩ := ih edit' frame'
    exact ⟨s, .more port step read, shape, same⟩

end SSA.Pool.RoundDisclosure.Proofs
