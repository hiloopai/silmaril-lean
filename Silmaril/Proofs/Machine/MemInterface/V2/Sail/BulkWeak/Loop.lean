module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs

/-! # One local proof rule for both weak machines -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T S : Type} {R : Region} {t : T} {H : Handler T S} {env : S → S → Prop}
  {ok : S → Prop} {heap : S → Mem}

structure Laws (H : Handler T S) (env : S → S → Prop) (R : Region) (t : T)
    (ok : S → Prop) (heap : S → Mem) : Prop where
  frame : ∀ {s u}, Frame H env R t s u → ok s → ok u ∧ Agree R (heap u) (heap s)
  read : ∀ {a b s u}, R a → Read H t a b s u → ok s →
    ok u ∧ Agree R (heap u) (heap s) ∧ heap s a = some b
  write : ∀ {a b s u}, R a → Write H t a b s u → ok s →
    ok u ∧ Agree R (heap u) (writeMem (heap s) a [b])

theorem agree_trans {a b c : Mem} (h : Agree R a b) (g : Agree R b c) : Agree R a c :=
  fun x hx => (h x hx).trans (g x hx)

theorem single_read {h : Mem} {a : Nat} {b : Byte}
    (r : readMem h a 1 = some [b]) : h a = some b := by
  cases e : h a <;> simp [readMem, e] at r
  simp [r]

theorem single_write (h : Mem) (a : Nat) (b : Byte) :
    writeMem h a [b] = Bulk.put h a (some b) := by
  funext x
  by_cases e : x = a
  · simp [writeMem, entryByte, Bulk.put, e]
  · have off : entryByte a [b] x = none := (RA.entry_none ..).mpr (by simp [RA.InSpan]; omega)
    simp [writeMem, Bulk.put, off, e]

theorem closure {rel : S → S → Prop}
    (one : ∀ {s u}, rel s u → ok s → ok u ∧ Agree R (heap u) (heap s))
    {s u : S} (steps : Relation.ReflTransGen rel s u) (hs : ok s) :
    ok u ∧ Agree R (heap u) (heap s) := by
  induction steps with
  | refl => exact ⟨hs, fun _ _ => rfl⟩
  | tail _ last ih =>
    obtain ⟨good, eq⟩ := one last ih.1
    exact ⟨good, agree_trans eq ih.2⟩

private theorem one {c : Bulk.Call} (laws : Laws H env R t ok heap) (cover : Covers R c)
    {s u : S} {i : Nat} (lt : i < c.count) {h : Mem}
    (run : iteration H (Gap H env R t) t c i s u) (hs : ok s) (eq : Agree R (heap s) h) :
    ok u ∧ Agree R (heap u) (Bulk.put h (c.dst+i) ((c.op.input some).get h i)) := by
  obtain ⟨a, b, v, w, before, read, between, write⟩ := run
  obtain ⟨ha, ea⟩ := closure (rel := Frame H env R t) laws.frame before hs
  have input : ok v ∧ Agree R (heap v) h ∧ (c.op.input some).get h i = some b := by
    cases e : c.op with
    | memset z =>
      simp only [e, Bulk.Op.source, Bulk.Op.input, Bulk.Input.get] at read
      obtain ⟨value, rfl⟩ := read
      exact ⟨ha, agree_trans ea eq, value⟩
    | memcpy x | memmove x =>
      have hx := cover.src x (by simp [e, Bulk.Op.source]) i lt
      simp only [e, Bulk.Op.source] at read
      obtain ⟨hv, ev, value⟩ := laws.read hx read ha
      have atSrc := agree_trans ea eq
      exact ⟨hv, agree_trans ev atSrc, (atSrc _ hx).symm.trans value⟩
  obtain ⟨hw, ew⟩ := closure (rel := Frame H env R t) laws.frame between input.1
  obtain ⟨hu, eu⟩ := laws.write (cover.dst i lt) write hw
  rw [single_write] at eu
  rw [input.2.2]
  refine ⟨hu, agree_trans eu ?_⟩
  intro x hx
  simp only [Bulk.put, agree_trans ew input.2.1 x hx]

theorem sound {c : Bulk.Call} (laws : Laws H env R t ok heap) (cover : Covers R c)
    {s u : S} (run : Run H (Gap H env R t) t c s u) (hs : ok s) :
    ok u ∧ Agree R (heap u) (Bulk.paint (c.op.input some) c.dst 0 c.count (heap s)) := by
  let q := c.op.input some
  let back := q.backward c.dst
  let step := iteration H (Gap H env R t) t c
  have loop : ∀ n k v, k+n ≤ c.count → Bulk.Chain step back k n s v →
      ok v ∧ Agree R (heap v) (Bulk.walk back q c.dst k n (heap s)) := by
    intro n
    induction n with
    | zero =>
      rintro k v _ rfl
      exact ⟨hs, fun _ _ => rfl⟩
    | succ n ih =>
      rintro k v lt ⟨w, prev, last⟩
      obtain ⟨hw, eq⟩ := ih _ _ (by split <;> omega) prev
      exact one laws cover (by split <;> omega) last hw eq
  obtain ⟨v, steps, after⟩ := run
  obtain ⟨hv, eq⟩ := loop _ _ _ (by omega) steps
  obtain ⟨hu, eu⟩ := closure (rel := Frame H env R t) laws.frame after hv
  rw [← Bulk.walk_eq]
  exact ⟨hu, agree_trans eu eq⟩

theorem returns {c : Bulk.Call} {p : T → Mem → Bulk.Policy} {h u : Mem}
    (guard : Bulk.Allowed (Bulk.SC.checked (p t h) h) c)
    (eq : Agree R u (Bulk.paint (c.op.input some) c.dst 0 c.count h)) :
    Returns R p t c h u :=
  ⟨_, (Bulk.spec_ok ..).mpr ⟨guard, rfl, rfl⟩, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs
