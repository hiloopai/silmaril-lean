module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryPeers
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Plans

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy PeerRelated Script)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site Cycling)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed FrameTransport Programs)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open PhaseScheduler (Model)
open OpenCall (seq)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (alias_transport)

private theorem parent_pair {m : Model} {plan : Plan} (cert : plan.Certified m.scalarRel) :
    PeerRelated m.scalarRel plan.shallow.parent
      (if plan.parentNext.isSome then .inr (.val []) else .inl (Plan.discard plan.shallow.parentT))
      (if plan.parentNext.isSome then .inr (.val []) else .inl (Plan.discard plan.shallow.parentS)) := by
  have parent := (certified_split cert).1
  cases next : plan.parentNext with
  | none => exact .bind (by simpa only [next, Continuation] using parent)
  | some => exact .done

private theorem script_pair {r : OpenCall.ScalarRel} {fp : Footprint} {t s : Source.Expr}
    (script : Script r fp t s) : PeerRelated r fp (asThread t) (asThread s) := by
  cases script with
  | done => exact .done
  | write member values tail => exact .write member values tail

private theorem child_pair {m : Model} {plan : Plan} (cert : plan.Certified m.scalarRel) :
    PeerRelated m.scalarRel plan.shallow.child
      (asThread (if plan.next.isSome then .val [] else plan.shallow.childT))
      (asThread (if plan.next.isSome then .val [] else plan.shallow.childS)) := by
  have child := (certified_split cert).2.2
  cases next : plan.next with
  | none =>
    have script : Script m.scalarRel plan.shallow.child plan.shallow.childT plan.shallow.childS :=
      by simpa only [next, Continuation] using child
    exact script_pair script
  | some => exact .done

theorem parent_certificate {r : OpenCall.ScalarRel} {fs : List Footprint} {j : Nat} {plan parent : Plan}
    {t s : Pool} (cert : plan.Certified r) (next : plan.parentNext = some parent)
    (footprint : fs[j]? = some plan.shallow.parent)
    (target : t.threads[j + 1]? = some (.inl (Plan.discard plan.shallow.parentT)))
    (source : s.threads[j + 1]? = some (.inl (Plan.discard plan.shallow.parentS))) :
    Pending r fs j parent t s := by
  have shape := (certified_split cert).1
  rw [next] at shape
  obtain ⟨parentCert, same, codeT, codeS⟩ := shape
  rw [codeT] at target
  rw [codeS] at source
  exact ⟨parentCert, footprint.trans (congrArg some same), _, _, target, source, .bind (start_code parentCert)⟩

theorem child_certificate {r : OpenCall.ScalarRel} {program : OpenCall.Program} {fs : List Footprint}
    {j : Nat} {plan child : Plan} {t s t' s' : Pool}
    (cert : plan.Certified r) (next : plan.next = some child)
    (length : t.threads.length = fs.length + 1)
    (birth : Family.Birth program (j + 1) plan.shallow t s t' s') :
    Pending r (splitFootprints fs j plan.shallow.parent plan.shallow.child) fs.length child t' s' := by
  have shape := (certified_split cert).2.2
  rw [next] at shape
  have footprint : (splitFootprints fs j plan.shallow.parent plan.shallow.child)[fs.length]? =
      some plan.shallow.child := by
    rw [splitFootprints, List.getElem?_append_right (by simp)]
    simp
  obtain ⟨childCode, childFootprint, exprT, exprS⟩ := shape
  have ⟨foundT, foundS⟩ := birth.childSlots
  rw [length, exprT] at foundT
  rw [length, exprS] at foundS
  refine ⟨childCode, footprint.trans (congrArg some childFootprint), _, _, ?_, ?_, start_code childCode⟩
  · simpa only [(prefix_running (start_code childCode)).1] using foundT
  · simpa only [(prefix_running (start_code childCode)).2] using foundS

theorem match_ready_birth_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Option Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (frames : ∀ {fs t s}, framedRel fs t s → Example18.Entry.Interleaved.FinitePools.Frames m.scalarRel fs t s)
    (append : ∀ {fs t s j parent child pt ps ct cs}, framedRel fs t s → Split fs j parent child →
      PeerRelated m.scalarRel parent pt ps → PeerRelated m.scalarRel child (asThread ct) (asThread cs) →
      framedRel (splitFootprints fs j parent child)
        (replaceAndAppend t (j + 1) pt t.state [ct]) (replaceAndAppend s (j + 1) ps s.state [cs]))
    (policy : Policy m fs) (rel : RelatedFor m framedRel site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (readyT : t.threads[j + 1]? = some (.inl plan.forkTarget))
    (readyS : s.threads[j + 1]? = some (.inl plan.forkSource))
    (actual : Step (runtime m site).targetProgram t (j + 1) spawned t') :
    spawned = [plan.shallow.childT] ∧ Policy m (splitFootprints fs j plan.shallow.parent plan.shallow.child) ∧
      ∃ s', Family.Birth (runtime m site).sourceProgram (j + 1) plan.shallow t s t' s' ∧
        RelatedFor m framedRel site (splitFootprints fs j plan.shallow.parent plan.shallow.child) (consume plans j plan) t' s' ∧
        remaining (consume plans j plan) + 1 = remaining plans := by
  have cert := rel.atPending atPlan
  have notLoop := not_loop rel.loopOrdinary atPlan
  have length := viewFor_frames_length (m := m) (frames rel.framed)
  have loopBound : ∀ loop, site = some loop → loop.peer < fs.length := by
    intro loop marked
    subst site
    exact (List.getElem?_eq_some_iff.mp rel.loopPlace).1
  obtain ⟨rfl, rfl⟩ := fork_selected_inv readyT actual
  let nextT : Thread := .inl (seq (.val [.poison]) plan.shallow.parentT)
  let nextS : Thread := .inl (seq (.val [.poison]) plan.shallow.parentS)
  let t' := replaceAndAppend t (j + 1) nextT t.state [plan.shallow.childT]
  let s' := replaceAndAppend s (j + 1) nextS s.state [plan.shallow.childS]
  have source : Step (runtime m site).sourceProgram s (j + 1) [plan.shallow.childS] s' :=
    fork_selected readyS
  have split : Split fs j plan.shallow.parent plan.shallow.child :=
    ⟨cert.footprint, (certified_split cert.certified).2.1⟩
  have oldLookups (k : Nat) (old : k < t.threads.length) (other : k ≠ j + 1) :
      t'.threads[k]? = t.threads[k]? ∧ s'.threads[k]? = s.threads[k]? :=
    ⟨Fair.steps_other (.cons actual .refl) old (by simpa using other),
      Fair.steps_other (.cons source .refl) (by omega) (by simpa using other)⟩
  have lengthEq := length.1.trans length.2.symm
  have birth : Family.Birth (runtime m site).sourceProgram (j + 1) plan.shallow t s t' s' :=
    ⟨source, ⟨rfl, rfl⟩, ⟨append_length .., append_length ..⟩,
      ⟨append_child .., lengthEq.symm ▸ append_child s (j + 1) nextS plan.shallow.childS⟩, oldLookups⟩
  have frame := append rel.framed split (parent_pair cert.certified) (child_pair cert.certified)
  simp only [viewFor_state] at frame
  have viewT := view_append site plans plan t j nextT plan.shallow.childT
    (by rw [length.1, rel.length]) (fun loop mark => by have := loopBound loop mark; omega) notLoop
  have viewS := view_append site plans plan s j nextS plan.shallow.childS
    (by rw [length.2, rel.length]) (fun loop mark => by have := loopBound loop mark; omega) notLoop
  change framedRel _
    (replaceAndAppend (viewFor site plans t) (j + 1)
      (if plan.parentNext.isSome then .inr (.val []) else nextT) t.state
      [if plan.next.isSome then .val [] else plan.shallow.childT])
    (replaceAndAppend (viewFor site plans s) (j + 1)
      (if plan.parentNext.isSome then .inr (.val []) else nextS) s.state
      [if plan.next.isSome then .val [] else plan.shallow.childS]) at frame
  rw [← viewT, ← viewS] at frame
  refine ⟨rfl, split_policy policy split, s', birth, ⟨?_, frame, ?_, ?_, ?_, ?_⟩, consume_births atPlan⟩
  · simp [consume_length, splitFootprints, rel.length]
  · cases site with
    | none => trivial
    | some loop =>
      change (splitFootprints fs j plan.shallow.parent plan.shallow.child)[loop.peer]? = some [loop.place]
      rw [splitFootprints, List.getElem?_append_left (by simpa using loopBound loop rfl),
        List.getElem?_set_ne (notLoop loop rfl)]
      exact rel.loopPlace
  · cases site with
    | none => trivial
    | some loop =>
      change (consume plans j plan)[loop.peer]? = some none
      rw [consume_other _ (by rw [rel.length]; exact loopBound loop rfl) (notLoop loop rfl).symm]
      exact rel.loopOrdinary
  · cases site with
    | none => trivial
    | some loop =>
      have bound := loopBound loop rfl
      have kept := oldLookups (loop.peer + 1) (by omega) (fun eq => notLoop loop rfl (Nat.succ.inj eq.symm))
      change Cycling loop _ _
      rw [kept.1, kept.2]
      exact rel.loop
  · intro k other found
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [consume_length] at bound
    by_cases newborn : k = plans.length
    · subst k
      rw [consume_child] at found
      rw [rel.length]
      have next := Option.some.inj found
      have shape := (certified_split cert.certified).2.2
      rw [next] at shape
      obtain ⟨_, footprint, _, _⟩ := shape
      refine ⟨child_certificate cert.certified next length.1 birth, ?_⟩
      intro p member
      exact cert.publicByte p (List.mem_append_right _ (footprint.symm ▸ member))
    · have old : k < plans.length := by omega
      by_cases selected : k = j
      · subst k
        rw [consume_parent _ old] at found
        have footprint : (splitFootprints fs j plan.shallow.parent plan.shallow.child)[j]? =
            some plan.shallow.parent := by
          have within : j < fs.length := by rwa [rel.length] at old
          rw [splitFootprints, List.getElem?_append_left (by simpa using within), List.getElem?_set_self within]
        have next := Option.some.inj found
        have shape := (certified_split cert.certified).1
        rw [next] at shape
        obtain ⟨_, parentFootprint, _, _⟩ := shape
        refine ⟨parent_certificate cert.certified next footprint
          (append_parent nextT plan.shallow.childT (List.getElem?_eq_some_iff.mp readyT).1)
          (append_parent nextS plan.shallow.childS (List.getElem?_eq_some_iff.mp readyS).1), ?_⟩
        intro p member
        exact cert.publicByte p (List.mem_append_left _ (parentFootprint.symm ▸ member))
      · have previous := (consume_other plan old selected).symm.trans found
        have oldCert := rel.atPending previous
        have kept := oldLookups (k + 1) (by rw [rel.length] at old; omega)
          (fun eq => selected (Nat.succ.inj eq))
        refine ⟨⟨oldCert.certified, ?_, ?_⟩, oldCert.publicByte⟩
        · rw [splitFootprints, List.getElem?_append_left (by simpa [rel.length] using old),
            List.getElem?_set_ne (Ne.symm selected)]
          exact oldCert.footprint
        · rw [kept.1, kept.2]
          exact oldCert.code

theorem match_birth_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Option Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (frames : ∀ {fs t s}, framedRel fs t s → Example18.Entry.Interleaved.FinitePools.Frames m.scalarRel fs t s)
    (append : ∀ {fs t s j parent child pt ps ct cs}, framedRel fs t s → Split fs j parent child →
      PeerRelated m.scalarRel parent pt ps → PeerRelated m.scalarRel child (asThread ct) (asThread cs) →
      framedRel (splitFootprints fs j parent child)
        (replaceAndAppend t (j + 1) pt t.state [ct]) (replaceAndAppend s (j + 1) ps s.state [cs]))
    (policy : Policy m fs) (rel : RelatedFor m framedRel site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (runtime m site).targetProgram t (j + 1) spawned t')
    (nonempty : spawned ≠ []) :
    spawned = [plan.shallow.childT] ∧ Policy m (splitFootprints fs j plan.shallow.parent plan.shallow.child) ∧
      ∃ s', Family.Birth (runtime m site).sourceProgram (j + 1) plan.shallow t s t' s' ∧
        RelatedFor m framedRel site (splitFootprints fs j plan.shallow.parent plan.shallow.child) (consume plans j plan) t' s' ∧
        remaining (consume plans j plan) + 1 = remaining plans := by
  obtain ⟨eT, eS, lookupT, lookupS, code⟩ := (rel.atPending atPlan).code
  rcases pending_edges (frames rel.framed) (rel.atPending atPlan) code with ⟨rfl, rfl⟩ | ⟨_, _, _, _, edgeT, _⟩
  · exact match_ready_birth_for frames append policy rel atPlan lookupT lookupS actual
  · exact (nonempty (selected_inv lookupT edgeT actual).1).elim

theorem match_birth {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t')
    (nonempty : spawned ≠ []) :
    spawned = [plan.shallow.childT] ∧ Policy m (splitFootprints fs j plan.shallow.parent plan.shallow.child) ∧
      ∃ s', Family.Birth (installed m site).sourceProgram (j + 1) plan.shallow t s t' s' ∧
        Related m site (splitFootprints fs j plan.shallow.parent plan.shallow.child) (consume plans j plan) t' s' ∧
        remaining (consume plans j plan) + 1 = remaining plans :=
  match_birth_for (fun ⟨_, _, _, _, frames, _⟩ => frames) frame_append policy rel atPlan actual nonempty

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
