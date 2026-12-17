module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Transfers

/-! Returning paths with explicit heap and meter. The world has infinite fresh slack. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸


variable {X Y : Type} {s t v : State 𝔸} {x : X} {y : Y}
  {f : Cmd 𝔸 X} {k : X → Cmd 𝔸 Y}

def Out (f : Cmd 𝔸 X) (s : State 𝔸) (x : X) (t : State 𝔸) : Prop :=
  ∃ b, (f s).out b (x, t)

omit [Infinite 𝔸] in
theorem Out.seq (h : Out f s x t) (i : Out (k x) t y v) : Out (seq f k) s y v := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := i
  exact ⟨_, b, c, (x, t), hb, hc, rfl⟩

omit [Infinite 𝔸] in
theorem Out.split (h : Out (HeapTest.seq f k) s y v) :
    ∃ x t, Out f s x t ∧ Out (k x) t y v := by
  obtain ⟨_, b, c, ⟨x, t⟩, hb, hc, _⟩ := h
  exact ⟨x, t, ⟨b, hb⟩, c, hc⟩

omit [Infinite 𝔸] in
theorem finish (s : State 𝔸) (x : X) : ∃ t, s.2 = t.2 ∧ Out (pureC x) s x t := by
  obtain ⟨E, i⟩ := s.1.next
  exact ⟨(E, s.2), rfl, false, pure_out.mpr ⟨rfl, i, rfl, rfl⟩⟩

variable {P : Fam 𝔸 Unit (Heap 𝔸)} {u g : Heap 𝔸} {n : Meter 𝔸}

theorem restore (hh : s.1.Knows s.2) (hp : s.1.Knows P) (hu : u ∈ P.sat ()) (j : Join u g s.2) :
    ∃ t : State 𝔸, ∃ w ∈ P.sat (), s.1.Grows t.1 ∧ t.1.Knows t.2 ∧ Join w g t.2 ∧
      ∀ (n : Meter 𝔸) (k : Meter 𝔸 → Cmd 𝔸 X) y v,
        Out (k (push w.dom (pop u.dom n))) t y v → Out (reset P k n) s y v := by
  obtain ⟨D, a⟩ := s.1.next
  obtain ⟨E, b⟩ := D.next
  have hg := ((known_join j).mp hh).2.up a
  obtain ⟨B, _, m, c, w, hw, l, e⟩ := supply (P := P) b hg ⟨(), u, hu, s.2, join_comm j⟩
  have hm := (known_join l).mpr ⟨(known_take b c (hp.up a) e).2, hg.up b⟩
  refine ⟨(E, m), w, hw, a.trans b, hm, l, fun n k y v h => ?_⟩
  have ex : Out (run false (removePart P)) s ((), u) (D, g) :=
    ⟨false, rfl, a, ∅, World.empty, rfl, hu, j⟩
  have ih : Out (run false (addPart P)) (D, g) ((), w) (E, m) := ⟨false, rfl, b, B, c, hw, l, e⟩
  unfold reset withdraw deposit
  exact ex.seq (ih.seq h)

theorem restored {k : Meter 𝔸 → Cmd 𝔸 X}
    (h : Out (reset P k n) s x v) (d : P.Determinate) (hu : u ∈ P.sat ()) (j : Join u g s.2) :
    ∃ t : State 𝔸, ∃ w, Join w g t.2 ∧ Out (k (push w.dom (pop u.dom n))) t x v := by
  unfold reset withdraw deposit at h
  obtain ⟨⟨_, p⟩, i, ⟨_, _, _, _, _, _, a, l⟩, k'⟩ := h.split
  have e : i.2 = g := (d (join_comm l) (join_comm j) a hu).2
  have ep : p = u := join_cancel (e ▸ l) j
  subst p
  obtain ⟨⟨_, w⟩, t, ⟨_, _, _, _, _, _, q, _⟩, r⟩ := k'.split
  exact ⟨t, w, e ▸ q, r⟩

def alloc (w : Val 𝔸) (k : 𝔸 → Meter 𝔸 → Cmd 𝔸 X) (n : Meter 𝔸) :=
  seq (run false (al w)) fun x => k x (push {x} n)

theorem create {w : Val 𝔸} (hh : s.1.Knows s.2) (hw : s.1.Knows w) (j : Join u g s.2) :
    ∃ x, ∃ t : State 𝔸, s.1.Grows t.1 ∧ t.1.Knows t.2 ∧ Join u (g.set x w) t.2 ∧
      ∀ (n : Meter 𝔸) (k : 𝔸 → Meter 𝔸 → Cmd 𝔸 X) y v,
        Out (k x (push {x} n)) t y v → Out (alloc w k n) s y v := by
  obtain ⟨E, a⟩ := s.1.next
  obtain ⟨x, hx⟩ := a.2.nonempty
  have nx : x ∉ u.dom := fun z => hx.2 (known_dom ((known_join j).mp hh).1 z)
  have e : Out (run false (al w)) s x (E, s.2.set x w) :=
    ⟨false, rfl, a, {x}, by simpa [World.Binds], rfl, rfl⟩
  exact ⟨x, _, a, known_set (hh.up a) hx.1 (hw.up a),
    join_comm (Heap.join_set (join_comm j) nx w), fun _ _ _ _ h => e.seq h⟩

end SSA.HeapTest.Depth
