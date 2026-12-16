module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Route

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB RangeOwnership
open MixedScheduler (Rights Transfer)
open Protocol (RAState RAStep Tracks)
variable {X : Type} [SSA.Nom.Nominal Nat X] {q z : Cut X} {root : Nat}
  {es : List Event} {m n : Mem} {s d : RAState Nat} {r o : Rights}

private theorem replay_step {h : History Nat} {a : Action Nat}
    (seen : ∀ x, Tracks h s x) (st : RAStep s a d) (ok : detects .conflict h a = false) :
    Protocol.step (RA.finalMem s.bytes) a (RA.finalMem d.bytes) ∧ ∀ x, Tracks (record h a) d x := by
  cases st with
  | mem st =>
    obtain ⟨sc, next⟩ := Protocol.mem_step (Data := fun _ => True) (fun x _ => seen x)
      (fun _ _ => trivial) st ok
    exact ⟨sc, fun x => next x trivial⟩
  | sync t op =>
    refine ⟨?_, fun x => Protocol.sync_step (seen x) t op⟩
    change RA.finalMem (s.transfer (op.edge t).1 (op.edge t).2).bytes = RA.finalMem s.bytes
    unfold RAState.transfer
    split <;> rfl

private theorem carry {pre : List (Action Nat)} (path : Execution (Offer root) q es z)
    (mem : Execution RAStep s (es.map Event.action) d)
    (tr : Execution Transfer r pre o) (seen : Touched q.site.known pre)
    (inv : At root q.site (q.ledger.heap (RA.finalMem s.bytes)).bytes o)
    (views : ∀ x, Tracks (pre.foldl record []) s x) :
    Execution Protocol.step (RA.finalMem s.bytes) (es.map Event.action) (RA.finalMem d.bytes) ∧
    ∃ u v, Execution Transfer u (pre ++ es.map Event.action) v ∧
      Touched z.site.known (pre ++ es.map Event.action) ∧
      At root z.site (z.ledger.heap (RA.finalMem d.bytes)).bytes v := by
  induction path generalizing s r o pre with
  | nil =>
    cases mem
    simp only [List.map_nil, List.append_nil]
    exact ⟨.nil _, _, _, tr, seen, inv⟩
  | @cons _ y _ a _ offer _ ih =>
    cases mem with
    | cons step tail =>
      obtain ⟨_, _, route, used, next⟩ := extend inv tr seen offer.issue offer.admits
      have ok := MixedScheduler.clean_offer (MixedScheduler.transfer_clean route .conflict)
      obtain ⟨sc, views'⟩ := replay_step views step ok
      rw [← offer.next] at next
      obtain ⟨rest, out⟩ := ih tail route used (next _ sc) (by simpa using views')
      exact ⟨.cons sc rest, by simpa using out⟩

theorem replay (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z)
    (mem : Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) d) :
    Execution Protocol.step m (es.map Event.action) (RA.finalMem d.bytes) ∧
    ∃ u v, Execution Transfer u (es.map Event.action) v ∧ Touched z.site.known (es.map Event.action) ∧
      At root z.site (z.ledger.heap (RA.finalMem d.bytes)).bytes v :=
  carry path mem (.nil o) (by simp [Touched]) inv (fun _ => .inl rfl)

theorem embed (sc : Execution Protocol.step m (es.map Event.action) n) :
    ∃ d, Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) d ∧
      RA.finalMem d.bytes = n := by
  obtain ⟨I, init, next⟩ := Protocol.extendible (T := Nat) m
  suffices ∀ (xs : List Event) (s : RAState Nat), I s →
      Execution Protocol.step (RA.finalMem s.bytes) (xs.map Event.action) n →
      ∃ d, Execution RAStep s (xs.map Event.action) d ∧ RA.finalMem d.bytes = n from this es _ init sc
  intro xs
  induction xs with
  | nil =>
    intro s _ hs
    cases hs
    exact ⟨s, .nil _, rfl⟩
  | cons a xs ih =>
    intro s hs go
    cases go with
    | cons st tail =>
      obtain ⟨_, move, eq, good⟩ := next s hs _ _ st (by intro t x u v; cases a <;> simp [Event.action])
      obtain ⟨d, rest, hd⟩ := ih _ good (eq.symm ▸ tail)
      exact ⟨d, .cons move rest, hd⟩

theorem offered {y : Cut X} {e : Event} (inv : At root q.site (q.ledger.heap m).bytes o)
    (path : Execution (Offer root) q es z)
    (mem : Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) d)
    (last : Offer root z e y) : ∃ u v, Execution Transfer u (es.map Event.action ++ [e.action]) v := by
  obtain ⟨_, _, _, tr, seen, out⟩ := replay inv path mem
  obtain ⟨u, v, path, _⟩ := extend out tr seen last.issue last.admits
  exact ⟨u, v, path⟩

theorem calls_word {h : Alloc.Heap} (path : Execution (Offer root) q es z) :
    Execution Calls (q.ledger.heap m) es h ↔
      ∃ n, Execution Protocol.step m (es.map Event.action) n ∧ h = z.ledger.heap n := by
  induction path generalizing m with
  | nil =>
    constructor
    · intro go; cases go; exact ⟨_, .nil _, rfl⟩
    · rintro ⟨_, go, rfl⟩; cases go; exact .nil _
  | cons offer _ ih =>
    constructor
    · intro go
      cases go with
      | cons st tail =>
        obtain ⟨v, sc, he⟩ := (calls_iff offer.admits).mp st
        rw [he, ← offer.next] at tail
        obtain ⟨n, rest, eq⟩ := ih.mp tail
        exact ⟨n, .cons sc rest, eq⟩
    · rintro ⟨_, go, eq⟩
      cases go with
      | cons st tail =>
        have call := calls offer.admits st
        rw [← offer.next] at call
        exact .cons call (ih.mpr ⟨_, tail, eq⟩)

theorem table_safe {h k : Alloc.Heap} (go : Execution Calls h es k) : h.table.SafeAfter k.table := by
  induction go with
  | nil => exact Alloc.safe_refl _
  | cons st _ ih => exact Alloc.safe_trans (calls_safe st) ih

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
