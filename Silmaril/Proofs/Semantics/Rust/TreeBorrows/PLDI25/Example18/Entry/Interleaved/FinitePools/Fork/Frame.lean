module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Step

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved (SourceGrammar)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (physicalRank)
open OpenCall (seq)

private theorem index_lt {α : Type} {xs : List α} {i : Nat} {x : α} (atIndex : xs[i]? = some x) :
    i < xs.length := (List.getElem?_eq_some_iff.mp atIndex).1

private theorem split_length (fs : List Footprint) (j : Nat) (parent child : Footprint) :
    (splitFootprints fs j parent child).length = fs.length + 1 := by simp [splitFootprints]

private theorem split_at_parent {fs : List Footprint} {j : Nat} {parent child : Footprint}
    (split : Split fs j parent child) : (splitFootprints fs j parent child)[j]? = some parent := by
  have old := index_lt split.original
  rw [splitFootprints, List.getElem?_append_left (by simpa using old), List.getElem?_set_self old]

private theorem split_at_child (fs : List Footprint) (j : Nat) (parent child : Footprint) :
    (splitFootprints fs j parent child)[fs.length]? = some child := by
  rw [splitFootprints, List.getElem?_append_right (by simp)]
  simp

private theorem split_at_other (fs : List Footprint) {j k : Nat} (parent child : Footprint)
    (old : k < fs.length) (other : k ≠ j) :
    (splitFootprints fs j parent child)[k]? = fs[k]? := by
  rw [splitFootprints, List.getElem?_append_left (by simpa using old), List.getElem?_set_ne other.symm]

private theorem split_index {fs : List Footprint} {j k : Nat} {parent child f : Footprint}
    (split : Split fs j parent child) (atIndex : (splitFootprints fs j parent child)[k]? = some f) :
    (k = j ∧ f = parent) ∨ (k = fs.length ∧ f = child) ∨
      (k < fs.length ∧ k ≠ j ∧ fs[k]? = some f) := by
  have bound := index_lt atIndex
  rw [split_length] at bound
  by_cases born : k = fs.length
  · subst k
    exact .inr (.inl ⟨rfl, Option.some.inj (atIndex.symm.trans (split_at_child ..))⟩)
  have old : k < fs.length := by omega
  by_cases selected : k = j
  · subst k
    exact .inl ⟨rfl, Option.some.inj (atIndex.symm.trans (split_at_parent split))⟩
  exact .inr (.inr ⟨old, selected, (split_at_other fs parent child old selected).symm.trans atIndex⟩)

private def origin (length j k : Nat) : Nat := if k = length then j else k

private theorem split_origin {fs : List Footprint} {j k : Nat} {parent child f : Footprint} {p : Sparse.Place}
    (split : Split fs j parent child) (atIndex : (splitFootprints fs j parent child)[k]? = some f) (mem : p ∈ f) :
    ∃ old, fs[origin fs.length j k]? = some old ∧ p ∈ old := by
  have selected := index_lt split.original
  rcases split_index split atIndex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨bound, _, atOld⟩
  · exact ⟨_, by simpa [origin, Nat.ne_of_lt selected] using split.original, List.mem_append_left _ mem⟩
  · exact ⟨_, by simpa [origin] using split.original, List.mem_append_right _ mem⟩
  · exact ⟨_, by simpa [origin, Nat.ne_of_lt bound] using atOld, mem⟩

private theorem split_disjoint {fs : List Footprint} {j i k : Nat} {parent child a b : Footprint}
    {p q : Sparse.Place} (m : Model) (policy : Policy m fs) (split : Split fs j parent child)
    (atI : (splitFootprints fs j parent child)[i]? = some a)
    (atK : (splitFootprints fs j parent child)[k]? = some b) (apart : i ≠ k)
    (memP : p ∈ a) (memQ : q ∈ b) : p.location.1 ≠ q.location.1 := by
  by_cases same : origin fs.length j i = origin fs.length j k
  · by_cases bornI : i = fs.length
    · subst i
      have atParent : j = k := by simpa [origin, Ne.symm apart] using same
      subst k
      have aEq := Option.some.inj (atI.symm.trans (split_at_child ..))
      have bEq := Option.some.inj (atK.symm.trans (split_at_parent split))
      subst a b
      exact (split.separate memQ memP).symm
    · by_cases bornK : k = fs.length
      · subst k
        have atParent : i = j := by simpa [origin, bornI] using same
        subst i
        have aEq := Option.some.inj (atI.symm.trans (split_at_parent split))
        have bEq := Option.some.inj (atK.symm.trans (split_at_child ..))
        subst a b
        exact split.separate memP memQ
      · exact (apart (by simpa [origin, bornI, bornK] using same)).elim
  · obtain ⟨_, fromI, inI⟩ := split_origin split atI memP
    obtain ⟨_, fromK, inK⟩ := split_origin split atK memQ
    exact policy.disjoint fromI fromK same inI inK

theorem split_policy {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    (policy : Policy m fs) (split : Split fs j parent child) :
    Policy m (splitFootprints fs j parent child) := by
  constructor
  · intro k f atIndex p mem
    obtain ⟨_, old, inside⟩ := split_origin split atIndex mem
    exact policy.permit old inside
  · intro i k a b atI atK apart p q memP memQ
    exact split_disjoint m policy split atI atK apart memP memQ

private theorem append_length (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr) :
    (replaceAndAppend p i next p.state [child]).threads.length = p.threads.length + 1 := by
  simp [replaceAndAppend, Concurrent.Pool.replace]

private theorem append_at_selected {p : Pool} {i : Nat} (next : Thread) (child : Source.Expr)
    (bound : i < p.threads.length) :
    (replaceAndAppend p i next p.state [child]).threads[i]? = some next := by
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left (by simpa using bound),
    List.getElem?_set_self bound]

private theorem append_at_child (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr) :
    (replaceAndAppend p i next p.state [child]).threads[p.threads.length]? = some (asThread child) := by
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_right (by simp)]
  simp

private theorem append_at_other {p : Pool} {i k : Nat} (next : Thread) (child : Source.Expr)
    (old : k < p.threads.length) (other : k ≠ i) :
    (replaceAndAppend p i next p.state [child]).threads[k]? = p.threads[k]? := by
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left (by simpa using old),
    List.getElem?_set_ne other.symm]

private theorem script_peer {m : Model} {f : Footprint} {t s : Source.Expr}
    (script : Script m.scalarRel f t s) : PeerRelated m.scalarRel f (asThread t) (asThread s) := by
  cases script with
  | done => exact .done
  | write mem related rest => exact .write mem related rest

private theorem script_grammar {m : Model} {f : Footprint} {t s : Source.Expr}
    (script : Script m.scalarRel f t s) : Entry.Scheduled.SourceContinuation m s := by
  induction script with
  | done => trivial
  | write _ _ _ ih => exact ⟨rfl, ⟨trivial, trivial⟩, ih⟩

theorem peer_grammar {m : Model} {f : Footprint} {t : Thread} {s : Source.Expr}
    (peer : PeerRelated m.scalarRel f t (.inl s)) : Entry.Scheduled.SourceContinuation m s := by
  cases peer with
  | write _ _ script => exact ⟨rfl, ⟨trivial, trivial⟩, script_grammar script⟩
  | bind script => exact ⟨rfl, trivial, script_grammar script⟩

theorem split_sites {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {admit : Sparse.Place → Prop}
    (before : ∀ {k : Nat} {f : Footprint}, fs[k]? = some f → ∀ {p}, p ∈ f → admit p)
    (split : Split fs j parent child) :
    ∀ {k : Nat} {f : Footprint}, (splitFootprints fs j parent child)[k]? = some f → ∀ {p}, p ∈ f → admit p := by
  intro k f found p member
  obtain ⟨_, atOld, inside⟩ := split_origin split found member
  exact before atOld inside

theorem frames_append {m : Model} {fs : List Footprint} {t s : Pool} {j : Nat} {parent child : Footprint}
    {pt ps : Thread} {ct cs : Source.Expr}
    (before : Frames m.scalarRel fs t s) (split : Split fs j parent child)
    (parentPair : PeerRelated m.scalarRel parent pt ps)
    (childPair : PeerRelated m.scalarRel child (asThread ct) (asThread cs)) :
    Frames m.scalarRel (splitFootprints fs j parent child)
      (replaceAndAppend t (j + 1) pt t.state [ct])
      (replaceAndAppend s (j + 1) ps s.state [cs]) := by
  obtain ⟨_, _, _, _, _, permitT, permitS⟩ := before.atPeer split.original
  refine ⟨?_, ?_, ?_⟩
  · rw [append_length, before.targetLength, split_length]
  · rw [append_length, before.sourceLength, split_length]
  · intro k f atIndex
    rcases split_index split atIndex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨old, other, found⟩
    · have bound := index_lt split.original
      exact ⟨pt, ps, append_at_selected _ _ (by rw [before.targetLength]; omega),
        append_at_selected _ _ (by rw [before.sourceLength]; omega), parentPair,
        fun p mem => permitT p (List.mem_append_left _ mem),
        fun p mem => permitS p (List.mem_append_left _ mem)⟩
    · exact ⟨_, _, by rw [← before.targetLength]; exact append_at_child ..,
        by rw [← before.sourceLength]; exact append_at_child .., childPair,
        fun p mem => permitT p (List.mem_append_right _ mem),
        fun p mem => permitS p (List.mem_append_right _ mem)⟩
    · obtain ⟨a, b, atT, atS, pair, pT, pS⟩ := before.atPeer found
      exact ⟨a, b, (append_at_other _ _ (by rw [before.targetLength]; omega) (by omega)).trans atT,
        (append_at_other _ _ (by rw [before.sourceLength]; omega) (by omega)).trans atS, pair, pT, pS⟩

theorem frame_append {m : Model} {fs : List Footprint} {t s : Pool} {j : Nat} {parent child : Footprint}
    {pt ps : Thread} {ct cs : Source.Expr}
    (related : Aliases.Related m fs t s) (split : Split fs j parent child)
    (parentPair : PeerRelated m.scalarRel parent pt ps)
    (childPair : PeerRelated m.scalarRel child (asThread ct) (asThread cs)) :
    Aliases.Related m (splitFootprints fs j parent child)
      (replaceAndAppend t (j + 1) pt t.state [ct])
      (replaceAndAppend s (j + 1) ps s.state [cs]) := by
  obtain ⟨mt, ms, mainT, mainS, before, main⟩ := related
  let t' := replaceAndAppend t (j + 1) pt t.state [ct]
  let s' := replaceAndAppend s (j + 1) ps s.state [cs]
  have framed := frames_append before split parentPair childPair
  have keepT : t'.threads[0]? = t.threads[0]? :=
    append_at_other _ _ (index_lt mainT) (Nat.zero_ne_add_one j)
  have keepS : s'.threads[0]? = s.threads[0]? :=
    append_at_other _ _ (index_lt mainS) (Nat.zero_ne_add_one j)
  refine ⟨mt, ms, keepT.trans mainT, keepS.trans mainS, framed, ?_⟩
  rcases main with entry | ⟨phase, grammar⟩
  · exact .inl entry
  · refine .inr ⟨phase, ?_⟩
    intro i e found
    cases i with
    | zero => exact grammar (keepS.symm.trans found)
    | succ k =>
      have bound := index_lt found
      rw [framed.sourceLength] at bound
      have present : ∃ f, (splitFootprints fs j parent child)[k]? = some f :=
        ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      obtain ⟨_, present⟩ := present
      obtain ⟨_, _, _, atS, paired, _, _⟩ := framed.atPeer present
      cases Option.some.inj (atS.symm.trans found)
      exact peer_grammar paired

theorem match_peer_fork {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {parentT parentS childT childS : Source.Expr} {t s t' : Pool} {spawned : List Source.Expr}
    (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child parentT parentS childT childS t s)
    (step : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [childT] ∧ Policy m (splitFootprints fs j parent child) ∧
      ∃ s', Matched m.sourceProgram (j + 1) childT childS t s t' s' ∧
        Aliases.Related m (splitFootprints fs j parent child) t' s' := by
  obtain ⟨rfl, rfl⟩ := fork_selected_inv pending.forkT step
  let nextT : Thread := .inl (seq (.val [.poison]) parentT)
  let nextS : Thread := .inl (seq (.val [.poison]) parentS)
  let t' := replaceAndAppend t (j + 1) nextT t.state [childT]
  let s' := replaceAndAppend s (j + 1) nextS s.state [childS]
  have sameLength := pending.targetLength.trans pending.sourceLength.symm
  have takeT : t'.threads[j + 1]? = some nextT :=
    append_at_selected _ _ (index_lt pending.forkT)
  have takeS : s'.threads[j + 1]? = some nextS :=
    append_at_selected _ _ (index_lt pending.forkS)
  have birthT : t'.threads[t.threads.length]? = some (asThread childT) := append_at_child ..
  have birthS : s'.threads[t.threads.length]? = some (asThread childS) :=
    sameLength.symm ▸ append_at_child s (j + 1) nextS childS
  have others (k : Nat) (old : k < t.threads.length) (other : k ≠ j + 1) :
      t'.threads[k]? = t.threads[k]? ∧ s'.threads[k]? = s.threads[k]? :=
    ⟨append_at_other _ _ old other, append_at_other _ _ (sameLength ▸ old) other⟩
  have frames : Frames m.scalarRel (splitFootprints fs j parent child) t' s' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [append_length, pending.targetLength, split_length]
    · rw [append_length, pending.sourceLength, split_length]
    · intro k footprint atIndex
      rcases split_index split atIndex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨old, other, atOld⟩
      · exact ⟨_, _, takeT, takeS, .bind pending.parentScript,
          fun p mem => pending.permitT p (List.mem_append_left _ mem),
          fun p mem => pending.permitS p (List.mem_append_left _ mem)⟩
      · rw [← pending.targetLength]
        exact ⟨_, _, birthT, birthS, script_peer pending.childScript,
          fun p mem => pending.permitT p (List.mem_append_right _ mem),
          fun p mem => pending.permitS p (List.mem_append_right _ mem)⟩
      · have preserved := others (k + 1) (by rw [pending.targetLength]; omega) (by omega)
        obtain ⟨a, b, atT, atS, pair, pt, ps⟩ := pending.others other atOld
        exact ⟨a, b, preserved.1.trans atT, preserved.2.trans atS, pair, pt, ps⟩
  have matched : Matched m.sourceProgram (j + 1) childT childS t s t' s' := by
    refine ⟨fork_selected pending.forkS, ⟨rfl, rfl⟩, ⟨append_length .., append_length ..⟩,
      ⟨birthT, birthS⟩, others, ?_, ?_, ?_, by simp [physicalRank, birthT]⟩
    · intro k old
      by_cases chosen : k = j + 1
      · subst k
        simp [activeAt, takeT, takeS, pending.forkT, pending.forkS, nextT, nextS]
      · have kept := others k old chosen
        simp only [activeAt, kept.1, kept.2, and_self]
    · unfold activeAt
      rw [birthT, birthS]
      cases pending.childScript <;> simp [asThread, Expr.toResult, seq]
    · intro k old
      by_cases chosen : k = j + 1
      · subst k
        simp [physicalRank, takeT, pending.forkT, nextT, seq, Callee.rank, Callee.exprRank]
      · rw [physicalRank, physicalRank, (others k old chosen).1]
  refine ⟨rfl, split_policy policy split, s', matched, ?_⟩
  change Aliases.Related m (splitFootprints fs j parent child) t' s'
  obtain ⟨a, b, atT, atS, main⟩ := pending.main
  have zero := others 0 (by rw [pending.targetLength]; omega) (by omega)
  refine ⟨a, b, zero.1.trans atT, zero.2.trans atS, frames, ?_⟩
  rcases main with entry | ⟨phase, grammar⟩
  · exact .inl entry
  · refine .inr ⟨phase, ?_⟩
    intro i e running
    cases i with
    | zero =>
      exact grammar (Option.some.inj (atS.symm.trans (zero.2.symm.trans running)))
    | succ k =>
      have bound := index_lt running
      rw [frames.sourceLength] at bound
      have atIndex : ∃ f, (splitFootprints fs j parent child)[k]? = some f :=
        ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      obtain ⟨f, atIndex⟩ := atIndex
      obtain ⟨_, _, _, found, peer, _, _⟩ := frames.atPeer atIndex
      cases Option.some.inj (found.symm.trans running)
      exact peer_grammar peer

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork
