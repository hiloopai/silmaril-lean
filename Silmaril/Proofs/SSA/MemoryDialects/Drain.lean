module

public import Silmaril.SSA.MemoryDialects.Defs

/-! Only finitely many queues can receive a store in a finite prefix. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects
open Silmaril.SSA.MemoryDialects

variable {V : Type} [DecidableEq V] {b b' : Buffered V} {es : List (Event V)}

private theorem extend {c : Buffered V} (path : (tso V).Path b es b')
    (tail : (tso V).Path b' [] c) : (tso V).Path b es c := by
  induction path with
  | nil => exact tail
  | silent step _ ih => exact .silent step (ih tail)
  | visible step _ ih => exact .visible step (ih tail)

private theorem drain_one (t : Nat) (q : Buffer V) (eq : b.queue t = q) :
    ∃ c, (tso V).Path b [] c ∧ c.queue = Function.update b.queue t [] := by
  induction q generalizing b with
  | nil => exact ⟨b, .nil _, by simp [← eq]⟩
  | cons w rest ih =>
    obtain ⟨a, v⟩ := w
    obtain ⟨c, path, last⟩ := ih (b := ⟨b.shared.put a v, Function.update b.queue t rest⟩) (by simp)
    exact ⟨c, .silent (Flush.head eq) path, by simpa [Function.update_idem] using last⟩

private def Covers (ids : List Nat) (b : Buffered V) := ∀ t, t ∉ ids → b.queue t = []

private theorem drain_all {ids} (cover : Covers ids b) :
    ∃ c, (tso V).Path b [] c ∧ c.drained := by
  induction ids generalizing b with
  | nil => exact ⟨b, .nil _, fun t => cover t (by simp)⟩
  | cons t ids ih =>
    obtain ⟨c, head, eq⟩ := drain_one t (b.queue t) rfl
    have next : Covers ids c := by
      intro u no
      rw [eq]
      by_cases he : u = t
      · simp [he]
      · rw [Function.update_of_ne he]
        exact cover u (by simp [he, no])
    obtain ⟨last, tail, empty⟩ := ih next
    exact ⟨last, extend head tail, empty⟩

private theorem covered (path : (tso V).Path b es b') {ids} (cover : Covers ids b) :
    ∃ ids', Covers ids' b' := by
  induction path generalizing ids with
  | nil => exact ⟨ids, cover⟩
  | silent flush _ ih =>
    change Flush _ _ at flush
    cases flush with
    | @head t a v rest eq =>
      apply ih (ids := t :: ids)
      intro u no
      simp only [List.mem_cons, not_or] at no
      simpa [no.1] using cover u no.2
  | visible issue _ ih =>
    change TSOStep _ _ _ at issue
    cases issue with
    | sync => exact ih cover
    | @cell t a k =>
      apply ih (ids := t :: ids)
      intro u no
      simp only [List.mem_cons, not_or] at no
      cases k <;> simpa [Buffered.after, Buffered.enqueue, no.1] using cover u no.2

theorem drain_path {s : World V} (path : (tso V).Path s.embed es b) :
    ∃ c, (tso V).Path b [] c ∧ (tso V).Path s.embed es c ∧ c.drained := by
  obtain ⟨ids, cover⟩ := covered path (ids := []) (fun _ _ => rfl)
  obtain ⟨c, tail, empty⟩ := drain_all cover
  exact ⟨c, tail, extend path tail, empty⟩

end Silmaril.Proofs.SSA.MemoryDialects
