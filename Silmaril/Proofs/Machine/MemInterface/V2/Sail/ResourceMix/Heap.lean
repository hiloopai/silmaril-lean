module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Heap.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Proofs

open CategoryTheory
open Alloc (Heap Ref)
open Institution

variable {B : Interface.{0, 0}} {T G L : Type} {p : Alloc.Policy} {g : Guard T L}
    {locks : Control.Handler B T G (Heap × L)} {m : Bulk.Mask} {s u : Heap × L}

theorem sqlite_keeps [DecidableEq T] (mode : SQLiteMutex.Mode) :
    KeepsHeap (SQLiteMutex.extra (T := T) mode heapSync) := by
  rintro t c r e s u ⟨_, d, _, _, _, h⟩
  unfold SQLiteMutex.publish at h
  split at h
  · exact h.1
  · exact h

private theorem frame_safe (ht : u.1.table = s.1.table) (hl : u.2 = s.2) : g.Safe s u := by
  refine ⟨ht ▸ Alloc.safe_refl _, ?_⟩
  simp only [Guard.Backed, Heap.check, ht, hl, imp_self]

private theorem memory_safe {t c r e}
    (h : (protectedHeap p g locks).base.handle t c r e s u) : g.Safe s u := by
  obtain ⟨_, _, ⟨_, b, eq⟩, hl⟩ := h
  exact frame_safe ((congrArg (fun out => out.2.table) eq).symm.trans
    (Alloc.access_table ..)) hl.symm

private theorem alloc_safe {t c r e}
    (h : (protectedHeap p g locks).left t c r e s u) : g.Safe s u := by
  obtain ⟨_, commit, ⟨_, _, a, _, _, eq⟩, hl⟩ := h
  refine ⟨?_, ?_⟩
  · change u.1 = (Alloc.step s.1 a c).2 at eq
    rw [eq]
    exact Alloc.step_safe ..
  intro backed x hx
  rw [← hl] at hx
  simp only [Heap.check, ← commit x hx]
  exact backed x hx

private theorem lock_safe (keeps : KeepsHeap locks) {t c r e}
    (h : (protectedHeap p g locks).right t c r e s u) : g.Safe s u := by
  have eq := keeps h.1
  refine ⟨by rw [eq]; exact Alloc.safe_refl _, ?_⟩
  intro backed x hx
  rw [eq]
  exact (h.2 x hx).elim (backed x) id

theorem bulk_frame {t c r e} (h : bulkHandler m g t c r e s u) :
    u.1.table = s.1.table ∧ u.2 = s.2 := by
  have run := h.2
  unfold Bulk.Port.spec Bulk.Port.run at run
  obtain ⟨out, _, eq⟩ := Option.map_eq_some_iff.mp run
  cases out <;> cases eq <;> exact ⟨rfl, rfl⟩

private theorem step_safe (keeps : KeepsHeap locks) {a}
    (h : Letter.step (realize.obj (withBulk p g locks m)) a s u) : g.Safe s u := by
  cases a with
  | env => exact h.elim
  | call t c r e =>
    rcases c with (((c | c) | c) | c) <;> rcases e with (((e | e) | e) | e)
    all_goals first
      | exact h.elim
      | exact memory_safe (locks := locks) h
      | exact alloc_safe (locks := locks) h
      | exact lock_safe (p := p) (g := g) (c := c) (e := e) (t := t) (r := r) keeps h
      | exact frame_safe (bulk_frame h).1 (bulk_frame h).2

theorem path_safe (keeps : KeepsHeap locks) {w}
    (h : path (realize.obj (withBulk p g locks m)) w s u) : g.Safe s u := by
  induction w generalizing s with
  | nil => cases h; exact frame_safe rfl rfl
  | cons a w ih =>
    obtain ⟨v, hv, hu⟩ := h
    have first := step_safe keeps hv
    have rest := ih hu
    exact ⟨Alloc.safe_trans first.1 rest.1, fun hb => rest.2 (first.2 hb)⟩

theorem pin_live {x : Ref} (hb : g.Backed s) (hx : x ∈ g.pins s.2) :
    ∃ b ∈ s.1.table.live, b.generation = x.generation := by
  have ok := hb x hx
  cases h : s.1.check x .write 1 with
  | error e => rw [h] at ok; contradiction
  | ok b => exact ⟨b, (Alloc.checked_live h).1, (Alloc.checked_live h).2.1⟩

theorem no_free {t e} {x y : Ref} (v : s.1.table.Valid) (hb : g.Backed s)
    (pin : x ∈ g.pins s.2) (same : y.generation = x.generation) :
    ¬ (protectedHeap p g locks).left t (.free (some y)) (.ok ()) e s u := by
  intro h
  have backed := (alloc_safe h).2 hb
  obtain ⟨_, _, ⟨_, _, _, _, ok, eq⟩, hl⟩ := h
  obtain ⟨b, live, gen⟩ := pin_live backed (hl ▸ pin)
  change u.1 = (Alloc.release s.1 (some y)).2 at eq
  rw [eq] at live
  exact (Alloc.freed_dead v ok.symm).2 b live (gen.trans same.symm)

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Proofs
