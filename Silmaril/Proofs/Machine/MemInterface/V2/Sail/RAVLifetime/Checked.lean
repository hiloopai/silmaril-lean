module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Observations
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Rebind

/-! Uniqueness of the checked allocator reply, and synchronized backing words. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
open LifetimeOwnership RaceUB
open Silmaril.X86.MemoryModel.Tso (Byte Execution xembed)
open _root_.SSA.Nom
variable {V : View} {g : History} {a b i j : Nat} {h k u : Alloc.Heap} {es : List Event}

theorem names_exist (ha : Fresh (initial V g) a) (hb : Fresh (initial V g) b)
    (pos : 0 < a) (next : 0 < b) (ne : a ≠ b) : ∃ i j, Names (initial V g) a b i j := by
  let D : Finset Nat := insert 0 (insert a (insert b (supp (initial V g).views ∪ supp g)))
  obtain ⟨i, hi⟩ := Finset.exists_notMem D
  obtain ⟨j, hj⟩ := Finset.exists_notMem (insert i D)
  simp only [D, Finset.mem_insert, Finset.mem_union, not_or] at hi hj
  have fi : Fresh (initial V g) i := hi.2.2.2
  have fj : Fresh (initial V g) j := hj.2.2.2.2
  refine ⟨i, j, ?_, ?_, ?_⟩
  · simp; grind
  · simp; grind
  · simp [fi, fj, ha, hb]

private theorem unique {e : Event} (x : Calls h e k) (y : Calls h e u) : k = u := by
  cases e with
  | sync => exact x.trans y.symm
  | free | read | write => exact congrArg Prod.snd (x.symm.trans y)
  | alloc =>
    obtain ⟨p, born, put⟩ := x
    obtain ⟨q, made, init⟩ := y
    have eq : p = q := congrArg Prod.snd (born.symm.trans made)
    subst q
    exact congrArg Prod.snd (put.symm.trans init)

private theorem same (x : Execution Calls h es k) (y : Execution Calls h es u) : k = u := by
  induction x with
  | nil => cases y; rfl
  | cons p _ ih =>
    cases y with
    | cons q tail => exact ih (unique q p ▸ tail)

private theorem load {c : Cell} {t : Nat} {v w : Byte} {ys zs : List Event}
    (x : Execution Calls h (es ++ .read t c v :: ys) k)
    (y : Execution Calls h (es ++ .read t c w :: zs) u) : v = w := by
  induction es generalizing h with
  | nil =>
    cases x with
    | cons p _ =>
      cases y with
      | cons q _ => exact Except.ok.inj (congrArg Prod.fst (p.symm.trans q))
  | cons _ _ ih =>
    cases x with
    | cons p xs =>
      cases y with
      | cons q ys => exact ih xs (unique q p ▸ ys)

theorem checked_iff (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) (v : Byte) :
    Checked g h (word a b h.table.next i j v) k ↔ v = 1 ∧ k = Handoff.result (Handoff.result h) := by
  have hd := names.distinct
  have hz := names.root
  simp at hd hz
  have out (x) (hx : x ∈ [i, a, b, j]) : x ∉ supp (SSA.RAV.erase g) :=
    fun e => (names.outside x hx).2 (SSA.RAV.supp_erase_subset _ e)
  obtain ⟨z, offer, go⟩ := generate (i := i) (j := j) ha hb (by grind)
    (by simp [out i (by simp)]; grind) (by simp [out j (by simp)]; grind) (by grind)
  constructor
  · rintro ⟨_, _, other⟩
    have reply : v = 1 := load (es := (word a b h.table.next i j 1).take 10)
      (c := ⟨b, h.table.next + 1⟩) (t := 0) other go
    subst v
    exact ⟨rfl, same other go⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨z, offer, go⟩

theorem initial_heap (h : Alloc.Heap) :
    (Workers.entry (SSA.RAV.erase g) h).ledger.heap h.bytes = h := by
  cases h
  dsimp only [Workers.entry, Ledger.heap]
  simp

theorem backing_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ z s, Execution (Offer 0) (Workers.entry (SSA.RAV.erase g) h) es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      k = z.ledger.heap (RA.finalMem s.bytes)) ↔ Checked g h es k := by
  have mask := initial_heap (g := g) h
  obtain ⟨_, inv⟩ := RangeOwnership.of_certified (Workers.certified (SSA.RAV.erase g))
    (show SchedulerRA.agrees ((Workers.entry (SSA.RAV.erase g) h).ledger.heap h.bytes).bytes _ by rw [mask]; exact eq)
  constructor
  · rintro ⟨z, s, o, step, out⟩
    exact ⟨z, o, mask ▸ (ra_iff_calls inv o).1 ⟨s, step, out⟩⟩
  · rintro ⟨z, o, c⟩
    obtain ⟨s, step, out⟩ := (ra_iff_calls inv o).2 (mask.symm ▸ c)
    exact ⟨z, s, o, step, out⟩

theorem drained_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ z m, Execution (Offer 0) (Workers.entry (SSA.RAV.erase g) h) es z ∧
      Execution Buffered (xembed h.bytes) es (xembed m) ∧ k = z.ledger.heap m) ↔ Checked g h es k := by
  have mask := initial_heap (g := g) h
  obtain ⟨_, inv⟩ := RangeOwnership.of_certified (Workers.certified (SSA.RAV.erase g))
    (show SchedulerRA.agrees ((Workers.entry (SSA.RAV.erase g) h).ledger.heap h.bytes).bytes _ by rw [mask]; exact eq)
  constructor
  · rintro ⟨z, m, o, step, out⟩
    exact ⟨z, o, mask ▸ (tso_iff_calls inv o).1 ⟨m, step, out⟩⟩
  · rintro ⟨z, o, c⟩
    obtain ⟨m, step, out⟩ := (tso_iff_calls inv o).2 (mask.symm ▸ c)
    exact ⟨z, m, o, step, out⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
