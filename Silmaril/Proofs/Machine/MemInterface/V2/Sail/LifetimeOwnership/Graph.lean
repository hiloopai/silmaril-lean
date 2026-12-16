module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Graph
public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Buffered

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB RangeOwnership
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q z : Cut X} {m : Mem}
  {es : List Event} {e : Event} {o : MixedScheduler.Rights} {s d : Protocol.RAState Nat}

theorem visible_iff : Visible.Runs (schedule root) q es z ↔ Execution (Offer root) q es z := by
  constructor
  · rintro ⟨_, go, rfl⟩
    induction go with
    | refl => exact .nil _
    | @stepL _ tick _ _ _ st _ ih =>
      cases tick with
      | effect => exact .cons st.2 ih
      | _ => exact st.elim
  · intro go
    induction go with
    | nil => exact ⟨[], .refl, rfl⟩
    | @cons _ _ _ e _ st _ ih =>
      obtain ⟨ticks, tail, rfl⟩ := ih
      exact ⟨.effect e.thread e :: ticks, .stepL ⟨rfl, st⟩ tail, rfl⟩

theorem raSteps_iff : Execution raStep s es d ↔ Execution Protocol.RAStep s (es.map Event.action) d := by
  induction es generalizing s with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil _
  | cons e es ih =>
    constructor
    · intro h; cases h with | cons st tail => exact .cons st (ih.mp tail)
    · intro h; cases h with | cons st tail => exact .cons st (ih.mpr tail)

private theorem last_offer (path : Execution (Offer root) q (es ++ [e]) z) :
    ∃ y, Execution (Offer root) q es y ∧ Offer root y e z := by
  induction es generalizing q with
  | nil => cases path with | cons st tail => cases tail; exact ⟨_, .nil _, st⟩
  | cons a es ih =>
    cases path with
    | cons st rest =>
      obtain ⟨_, path, last⟩ := ih rest
      exact ⟨_, .cons st path, last⟩

theorem no_fault (inv : At root q.site (q.ledger.heap m).bytes o) (p : Policy) :
    ¬ Fault (schedule root) Event.action p Calls q (q.ledger.heap m) ∧
    ¬ Fault (schedule root) Event.action p raStep q (Protocol.RAState.embed (RA.initial m)) ∧
    ¬ Fault (schedule root) Event.action p Buffered q (xembed m) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rintro ⟨_, _, _, _, ctrl, run, _, hit⟩
    obtain ⟨_, path, last⟩ := last_offer (visible_iff.mp ctrl)
  · rw [calls_drf inv path run last p] at hit; cases hit
  · rw [ra_drf inv path (raSteps_iff.mp run) last p] at hit; cases hit
  · rw [tso_drf inv path run last p] at hit; cases hit

theorem accepts_iff (inv : At root q.site (q.ledger.heap m).bytes o) (p : Policy) (v : Mem) :
    Accepts (schedule root) Event.action p raStep (fun u => (z.ledger.heap (RA.finalMem u.bytes)).bytes)
        q z (Protocol.RAState.embed (RA.initial m)) es v ↔
      Accepts (schedule root) Event.action p Calls Alloc.Heap.bytes q z (q.ledger.heap m) es v := by
  obtain ⟨sc, ra, _⟩ := no_fault inv p
  constructor
  · intro run
    obtain ⟨path, ok, d, go, eq⟩ := run.resolve_left ra
    have h := (ra_iff_calls inv (visible_iff.mp path)).mp ⟨d, raSteps_iff.mp go, rfl⟩
    exact .inr ⟨path, ok, _, h, eq⟩
  · intro run
    obtain ⟨path, ok, h, go, eq⟩ := run.resolve_left sc
    obtain ⟨d, st, rfl⟩ := (ra_iff_calls inv (visible_iff.mp path)).mpr go
    exact .inr ⟨path, ok, d, raSteps_iff.mpr st, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
