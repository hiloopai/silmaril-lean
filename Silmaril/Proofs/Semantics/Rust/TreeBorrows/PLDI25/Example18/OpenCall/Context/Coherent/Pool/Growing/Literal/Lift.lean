module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel ResultRel)
open Example18.OpenCall.Context.Whole (CallTables)
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Coherent.Pool.Growing.Literal
open Example18.OpenCall.Context.Coherent.Pool.Writing
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers

private theorem add_fork {target source : Program} {slots : Nat → Component target source Eq}
    {r : Nat → Nat} {t s : Example18.Pool}
    (held : Example18.OpenCall.Context.Coherent.Pool.Related slots r t s)
    (parent child : Source.Result) :
    Related (Administrative.extend slots t.threads.length) r (withFork t parent child) (withFork s parent child) := by
  refine ⟨by simp [withFork, held.1], ?_⟩
  intro i a b atA atB
  simp only [withFork, List.length_append, List.length_singleton]
  by_cases old : i < t.threads.length
  · apply At.ordinary
    rw [Administrative.extend_old slots old]
    have oldS := held.1 ▸ old
    rw [withFork, List.getElem?_append_left old] at atA
    rw [withFork, List.getElem?_append_left oldS] at atB
    exact held.2 _ _ _ atA atB
  · have live := (List.getElem?_eq_some_iff.mp atA).1
    simp [withFork] at live
    have same : i = t.threads.length := by omega
    subst i
    simp [withFork] at atA
    rw [held.1] at atB
    simp [withFork] at atB
    cases atA
    cases atB
    refine .fork (.ordinary (Administrative.new_slot slots (Nat.le_refl _) (.result parent))) (fun _ => 1) ?_
    intro j fresh
    exact .ordinary (Administrative.new_slot slots (Nat.le_trans (Nat.le_succ _) fresh)
      (.discard (.val [.poison]) (.result child)))

theorem literal_adequacy {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    {p : Sparse.Place} {v w : Sparse.Scalar} {peerT peerS : Source.Expr}
    (related : StateRel scalar view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (byte : PublicAt scalar t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (tables : CallTables programT programS allowed scalar args)
    (argF : args argFT argFS) (argG : args argGT argGS)
    (writes : ∀ q, allowed q → Callee.PublicStore view owners loc t s q)
    (otherRef : ∀ q, allowed q → q.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0))
    (permits : Permits p t s) (peerAway : p.location.1 ≠ loc.1)
    (publicPeer : ¬ view.privateAt owners p.location) (calleeAway : ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (loopT : programT "spin" = some (Loop.fn p v)) (loopS : programS "spin" = some (Loop.fn p w))
    (values : scalar v w) (cycle : Cycle p v w peerT peerS) (parent child : Source.Result) :
    Adequacy programT programS Eq
      (withFork (Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.initial t loc old argFT argGT peerT true) parent child)
      (withFork (Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.initial s loc old argFS argGS peerS false) parent child) := by
  obtain ⟨block, policy, calls, cursor⟩ :=
    Writing.Literal.literal_cursor (programT := programT) (programS := programS)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS byte bounds tables argF argG writes otherRef zero
      permits peerAway publicPeer calleeAway
  let m := Scheduled.model programT programS allowed scalar args view owners s loc old block argFT argFS argGT argGS
  have writer : Loop.Tables m p v w := ⟨loopT, loopS, values⟩
  have pair := Writing.Literal.related policy calls writer
    (a := Allocation.entryExpr (.pointer loc old) argFT argGT true)
    (b := Allocation.entryExpr (.pointer loc old) argFS argGS false) cursor permits cycle
  exact Example18.OpenCall.Context.Coherent.Pool.Growing.adequacy
    (Administrative.compatible (Writing.Literal.compatible policy calls writer) 2)
    (add_fork pair parent child)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal
