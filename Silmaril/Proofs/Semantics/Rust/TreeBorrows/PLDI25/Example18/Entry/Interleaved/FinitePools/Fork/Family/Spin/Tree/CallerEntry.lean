module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Caller

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved (Prefix)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps StablePermit)

theorem entry_position_of_prefix {m : Model} {phase : Slot → Slot → Prop}
    {t s : Slot} {n : Nat} (pre : PrefixPairFor m phase n t s) :
    EntryPosition m phase t s := by
  cases n with
  | succ => exact .entry pre
  | zero =>
    cases pre with
    | pair target source phase =>
      cases target
      cases source
      exact .phase phase

private theorem prefix_edge {program : OpenCall.Program} {ref cell : Block}
    {e out : Source.Expr} {s next : Sparse.State}
    (checked : Source.PrimStep (Interleaved.Head program ref cell) e s out next []) :
    Scheduled.Step program s e (asThread out) next := by
  obtain ⟨frames, _, _, input, output, rule, _⟩ := checked
  exact ⟨out, ⟨frames, _, _, input, output, .inl rule⟩, rfl⟩

private theorem prefix_running {program : OpenCall.Program} {ref cell : Block}
    {n : Nat} {s last : Slot} (p : Prefix program ref cell (n + 1) s last) :
    ∃ e, s.1 = .inl e := by
  cases p
  exact ⟨_, rfl⟩

private theorem physical_prefix {program : OpenCall.Program} {ref cell : Block} {n : Nat}
    {a last : Slot} {p : Pool}
    (pre : Prefix program ref cell n a last) (atMain : p.threads[0]? = some a.1) (state : p.state = a.2) :
    ∃ p', Finite.Steps program p (List.replicate n 0) p' ∧
      p'.threads[0]? = some last.1 ∧ p'.state = last.2 ∧
      ∀ i, i ≠ 0 → p'.threads[i]? = p.threads[i]? := by
  induction pre generalizing p with
  | done => exact ⟨p, .refl, atMain, state, fun _ _ => rfl⟩
  | @advance n e out before after last checked _ ih =>
    change p.state = before at state
    have edge : Scheduled.Step program p.state e (asThread out) after := state.symm ▸ prefix_edge checked
    obtain ⟨p', run, atLast, state', unchanged⟩ :=
      ih (p := p.replace 0 _ _) (List.getElem?_set_self (List.getElem?_eq_some_iff.mp atMain).1) rfl
    refine ⟨p', .cons (empty_step_iff.mpr (.run atMain edge)) run, atLast, state', ?_⟩
    intro i apart
    exact (unchanged i apart).trans (List.getElem?_set_ne apart.symm)

theorem finish_entry {m : Model} {phase : Slot → Slot → Prop}
    {t s : Pool} {mt ms : Thread} {n : Nat}
    (atT : t.threads[0]? = some mt) (atS : s.threads[0]? = some ms)
    (pre : PrefixPairFor m phase n (mt, t.state) (ms, s.state)) :
    ∃ t' s', Finite.Steps m.targetProgram t (List.replicate n 0) t' ∧
      Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      Caller.At phase t' s' ∧
      ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? := by
  cases pre with
  | pair preT preS paired =>
    obtain ⟨t', runT, foundT, stateT, oldT⟩ := physical_prefix preT atT rfl
    obtain ⟨s', runS, foundS, stateS, oldS⟩ := physical_prefix preS atS rfl
    exact ⟨t', s', runT, runS, ⟨_, _, foundT, foundS, by simpa only [stateT, stateS]⟩,
      fun i apart => ⟨oldT i apart, oldS i apart⟩⟩

theorem entry_match_separate {m : Model} {phase : Slot → Slot → Prop}
    {t s t' : Pool} {mt ms : Thread} {n : Nat} {spawned : List Source.Expr}
    (atT : t.threads[0]? = some mt) (atS : s.threads[0]? = some ms)
    (pre : PrefixPairFor m phase (n + 1) (mt, t.state) (ms, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      Caller.At (EntryPosition m phase) t' s' ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, PhaseScheduler.Peer.Separate m p → StablePermit p t.state → StablePermit p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  cases pre with
  | pair a b paired =>
    cases a with
    | advance planT restT =>
      cases b with
      | advance planS restS =>
        have scheduledT := prefix_edge planT
        have scheduledS := prefix_edge planS
        have noFork := Finite.empty_of_ready atT ⟨_, _, scheduledT⟩ actual
        subst spawned
        cases empty_step_iff.mp actual with
        | run lookup edge =>
          cases Option.some.inj (atT.symm.trans lookup)
          obtain ⟨_, primitive, rfl⟩ := edge
          obtain ⟨frames, redex, reduct, input, output, rule, _⟩ := planT
          have eq := Scheduled.primitive_unique ⟨frames, redex, reduct, input, output, rule⟩ primitive
          cases eq
          refine ⟨rfl, _, empty_step_iff.mpr (.run atS scheduledS), ⟨_, _,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1,
            entry_position_of_prefix (.pair restT restS paired)⟩, ?_, ?_⟩
          · intro i apart
            exact ⟨List.getElem?_set_ne apart.symm, List.getElem?_set_ne apart.symm⟩
          · intro p policy permitT permitS
            have checked : Source.PrimStep (Interleaved.Head m.targetProgram m.loc.1 m.cell.location.1) _ _ _ _ [] :=
              ⟨frames, redex, reduct, input, output, rule, by assumption⟩
            exact ⟨(Interleaved.advance policy.protectedBlock policy.pointerBlock permitT
              (.advance checked restT) rfl scheduledT).2.1,
              (Interleaved.advance policy.protectedBlock policy.pointerBlock permitS
                (.advance planS restS) rfl scheduledS).2.1⟩

private theorem entry_match {m : Model} {phase : Slot → Slot → Prop}
    {t s t' : Pool} {mt ms : Thread} {n : Nat} {spawned : List Source.Expr}
    (atT : t.threads[0]? = some mt) (atS : s.threads[0]? = some ms)
    (pre : PrefixPairFor m phase (n + 1) (mt, t.state) (ms, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      Caller.At (EntryPosition m phase) t' s' ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, PhaseScheduler.Peer.Policy m p → StablePermit p t.state → StablePermit p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  obtain ⟨empty, s', edge, after, others, frame⟩ := entry_match_separate atT atS pre actual
  exact ⟨empty, s', edge, after, others, fun p policy => frame p policy.toSeparate⟩

theorem caller_with_entry {m : Model} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (caller : Caller m phase admit) : Caller m (EntryPosition m phase) admit where
  progress := by
    intro t s e position safe running
    obtain ⟨a, b, atT, atS, related⟩ := position
    cases Option.some.inj (atT.symm.trans running)
    cases related with
    | entry pre =>
      cases pre with
      | pair target source phase =>
        cases target with
        | advance checked rest => exact ⟨_, empty_step_iff.mpr (.run atT (prefix_edge checked))⟩
    | phase phase => exact caller.progress ⟨_, _, atT, atS, phase⟩ safe atT
  step := by
    intro t s t' spawned position safe actual
    obtain ⟨a, b, atT, atS, related⟩ := position
    cases related with
    | entry pre =>
      obtain ⟨empty, s', edge, after, _, frame⟩ := entry_match atT atS pre actual
      exact ⟨empty, 1, s', .cons edge .refl, after, (caller_step_other edge).1, nofun, fun p _ => frame p⟩
    | phase phase =>
      obtain ⟨empty, n, s', run, after, length, rank, frame⟩ := caller.step ⟨_, _, atT, atS, phase⟩ safe actual
      obtain ⟨a', b', foundT, foundS, after⟩ := after
      exact ⟨empty, n, s', run, ⟨a', b', foundT, foundS, .phase after⟩, length, rank, frame⟩
  overwrite := by
    intro t s p v w related admitted policy pt ps values
    cases related with
    | phase phase => exact .phase (caller.overwrite phase admitted policy pt ps values)
    | entry pre =>
      cases pre with
      | pair preT preS phase =>
        obtain ⟨_, byteT⟩ := pt.allocated
        obtain ⟨_, byteS⟩ := ps.allocated
        obtain ⟨runT, keepT⟩ := Interleaved.transport (v := v)
          policy.protectedBlock policy.pointerBlock byteT preT
        obtain ⟨runS, keepS⟩ := Interleaved.transport (v := w)
          policy.protectedBlock policy.pointerBlock byteS preS
        exact .entry (.pair runT runS (caller.overwrite phase admitted policy
          (PhaseScheduler.Peer.Reciprocal.preserve_permit keepT pt)
          (PhaseScheduler.Peer.Reciprocal.preserve_permit keepS ps) values))
  returned := by
    intro t s v position returned
    obtain ⟨a, b, atT, atS, related⟩ := position
    cases Option.some.inj (atT.symm.trans returned)
    cases related with
    | entry pre =>
      cases pre with
      | pair preT preS phase =>
        obtain ⟨_, impossible⟩ := prefix_running preT
        cases impossible
    | phase phase => exact caller.returned ⟨_, _, atT, atS, phase⟩ atT

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
