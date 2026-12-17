module

public import Silmaril.SSA.CASViewRefinement.Thms

/-!
# Clock bounds on Neel Krishnaswami's physical atomic RA scheduler

Independent invariants of initialized runs. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.CASTimestampCollapse

open Nom RAV
variable {A : Type}

/-- Every saved clock for address `l` is at most `t`, including publications
at *other* addresses and non-last messages. -/
structure Bounded (v : Views A) (m : Mem A) (l : A) (t : ℕ) : Prop where
  thread : ∀ i, (v.view i).ts l ≤ t
  lock : ∀ a, (v.lock a).ts l ≤ t
  message : ∀ a h, m.val a = some ⟨h⟩ → ∀ s e, h.msg s = some e → e.2.ts l ≤ t

/-- A necessary invariant of initialization from empty memory. Unallocated
addresses may retain positive clocks. No lower visibility bound is asserted. -/
structure Clocked (v : Views A) (m : Mem A) : Prop where
  chain : Atomic.Chain m
  bound : ∀ l h, m.val l = some ⟨h⟩ → Bounded v m l h.lastTs

end SSA.CASTimestampCollapse
