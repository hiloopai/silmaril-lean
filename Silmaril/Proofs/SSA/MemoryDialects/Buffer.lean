module

public import Silmaril.SSA.MemoryDialects.Defs

/-! Forwarding, propagation and reachable-state invariants. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects
open Silmaril.SSA.MemoryDialects

variable {V : Type}

theorem overlay_congr {h h' : Heap V} {a : Nat} (q : Buffer V) (eq : h a = h' a) :
    overlay h q a = overlay h' q a := by
  induction q generalizing h h' with
  | nil => exact eq
  | cons w _ ih =>
    apply ih
    by_cases e : a = w.1 <;> simp [e, eq]

theorem overlay_miss (h : Heap V) {a : Nat} {q : Buffer V}
    (miss : ∀ v, (a, v) ∉ q) : overlay h q a = h a := by
  induction q generalizing h with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨b, v⟩ := w
    have ne : a ≠ b := fun eq => miss v (by simp [eq])
    change overlay (Function.update h b (some v)) rest a = _
    rw [ih _ (fun x mem => miss x (.tail _ mem)), Function.update_of_ne ne]

theorem view_enqueue (s : Buffered V) (t a : Nat) (v : V) :
    (s.enqueue t a v).view t = Function.update (s.view t) a (some v) := by
  simp [Buffered.view, Buffered.enqueue, overlay, List.foldl_append]

theorem view_other {t u : Nat} (ne : u ≠ t) (s : Buffered V) (a : Nat) (v : V) :
    (s.enqueue t a v).view u = s.view u := by
  simp [Buffered.view, Buffered.enqueue, ne]

theorem view_flush {s : Buffered V} {t a : Nat} {v : V} {rest : Buffer V}
    (head : s.queue t = (a, v) :: rest) :
    (Buffered.mk (s.shared.put a v) (Function.update s.queue t rest)).view t = s.view t := by
  simp [Buffered.view, overlay, World.put, head]

private theorem put_mapped {s : World V} {a b : Nat} (v : V) (mapped : (s.heap b).isSome) :
    ((s.put a v).heap b).isSome := by
  by_cases e : b = a <;> simp [World.put, e, mapped]

private theorem control_live {c c' : Control} {t u : Nat} {op : Sync}
    (step : c.step t op = .ok c') (ne : u ≠ t) (live : (c.thread u).live) :
    (c'.thread u).live := by
  unfold Control.step at step
  split at step
  · contradiction
  cases op <;> simp only at step
  all_goals (repeat' split at step) <;> cases step
  all_goals first | exact live | simp only [Function.update_apply]
  all_goals split_ifs <;> simp_all [Thread.live]

theorem control_atomic {c c' : Control} {t : Nat} {op : Sync}
    (step : c.step t op = .ok c') : c'.atomic = c.atomic := by
  unfold Control.step at step
  split at step
  · contradiction
  cases op <;> simp only at step
  all_goals (repeat' split at step) <;> cases step <;> rfl

theorem flush_valid {s s' : Buffered V} (valid : s.valid) (step : Flush s s') : s'.valid := by
  cases step with
  | @head t a v rest head =>
    intro u b w mem
    have before : (b, w) ∈ s.queue u := by
      by_cases eq : u = t
      · subst u
        simp only [Function.update_self] at mem
        rw [head]
        exact .tail _ mem
      · simpa [eq] using mem
    exact ⟨put_mapped _ (valid u b w before).1, (valid u b w before).2⟩

theorem step_valid [DecidableEq V] {s s' : Buffered V} {e : Event V}
    (valid : s.valid) (step : TSOStep s e s') : s'.valid := by
  cases step with
  | @sync t op c empty ok =>
    intro u b w mem
    have ne : u ≠ t := by rintro rfl; simp [empty] at mem
    have old := valid u b w mem
    exact ⟨old.1, control_live ok ne old.2.1, by simpa [control_atomic ok] using old.2.2⟩
  | @cell t a k v live typed _ effect =>
    have direct : (Buffered.mk (s.shared.put a v) s.queue).valid :=
      fun u b w mem => ⟨put_mapped _ (valid u b w mem).1, (valid u b w mem).2⟩
    cases k with
    | read => exact valid
    | alloc => exact direct
    | cas => exact direct
    | write x =>
      have mapped : (s.shared.heap a).isSome := by
        by_cases present : ∃ y, (a, y) ∈ s.queue t
        · obtain ⟨y, hy⟩ := present
          exact (valid t a y hy).1
        · rw [Buffered.view, overlay_miss _ (fun y hy => present ⟨y, hy⟩)] at effect
          cases old : s.shared.heap a <;> simp [old, Access.effect] at effect ⊢
      intro u b w mem
      by_cases eq : u = t
      · subst u
        simp only [Buffered.after, Buffered.enqueue, Function.update_self, List.mem_append,
          List.mem_singleton, Prod.mk.injEq] at mem
        rcases mem with before | ⟨rfl, rfl⟩
        · exact valid t b w before
        · exact ⟨mapped, live, by simpa [Access.accepts, Buffered.after, Buffered.enqueue] using typed⟩
      · exact valid u b w (by simpa [Buffered.after, Buffered.enqueue, eq] using mem)

theorem path_valid [DecidableEq V] {s s' : Buffered V} {es : List (Event V)}
    (path : (tso V).Path s es s') (valid : s.valid) : s'.valid := by
  induction path with
  | nil => exact valid
  | silent flush _ ih => exact ih (flush_valid valid flush)
  | visible issue _ ih => exact ih (step_valid valid issue)

end Silmaril.Proofs.SSA.MemoryDialects
