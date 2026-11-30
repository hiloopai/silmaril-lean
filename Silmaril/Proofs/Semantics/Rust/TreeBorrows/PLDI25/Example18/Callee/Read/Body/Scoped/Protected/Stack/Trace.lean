module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Push
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Pop
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected (redex)
open Example18.Callee.Read.Scoped.Protected.Nested (Scope acquiredState)
open Example18.Callee.Read.Scoped.Protected.Stack
open Example18.Entry.Interleaved.FinitePools (pool)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit Separate)
open Entry (initCall)
open OpenCall (seq overwrite Program)
open Concurrent (PoolSteps LocalSteps)
open Example18.Entry.Scheduled (Step)

private theorem push_local {program : Program} {scope : Scope} {s : Sparse.State} {rest : Source.Expr}
    (opened : Step program s (pushExpr scope rest)
      (.inl (seq (.val [.callId scope.call]) (seq (redex scope.location scope.old scope.call) rest))) (initCall s))
    (tagged : Step program (initCall s) (seq (redex scope.location scope.old scope.call) rest)
      (.inl (seq (.val [.pointer scope.location scope.via]) rest)) (acquiredState scope s)) :
    LocalSteps (Step program) 4 (.inl (pushExpr scope rest)) s (asThread rest) (acquiredState scope s) := by
  have discardId := (Callee.Read.Scoped.checked [] (Callee.Read.Body.bind_head (program := program)
    (s := initCall s) (v := .callId scope.call) (binder := none) (body := seq (redex scope.location scope.old scope.call) rest))).1
  have discardPtr := (Callee.Read.Scoped.checked [] (Callee.Read.Body.bind_head (program := program)
    (s := acquiredState scope s) (v := .pointer scope.location scope.via) (binder := none) (body := rest))).1
  exact .cons opened (.cons discardId (.cons tagged (.cons discardPtr .refl)))

private theorem push_script {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s)
    {site : Reborrow} (admitted : site.Admitted m t s) (away : Away site.location.1 scopes)
    (restT restS : Source.Expr) :
    let top := site.fresh s
    LocalSteps (Step m.targetProgram) 4 (.inl (pushExpr top restT)) t (asThread restT) (acquiredState top t) ∧
    LocalSteps (Step m.sourceProgram) 4 (.inl (pushExpr top restS)) s (asThread restS) (acquiredState top s) ∧
    Held m (top :: scopes) (acquiredState top t) (acquiredState top s) := by
  let top := site.fresh s
  let retag := redex top.location top.old top.call
  obtain ⟨⟨openT, _, openS⟩, ⟨tagT, _, tagS, _⟩, after⟩ :=
    push held admitted away [.letRhs none (seq retag restT)] [.letRhs none (seq retag restS)]
      [.letRhs none restT] [.letRhs none restS]
  exact ⟨push_local openT tagT, push_local openS tagS, after⟩

private theorem keep_site {m : Model} {site : Reborrow} {t s : Sparse.State} {scope : Scope}
    (before : site.Admitted m t s) (apart : site.location.1 ≠ scope.location.1) :
    site.Admitted m (acquiredState scope t) (acquiredState scope s) := by
  have opened : site.Admitted m (initCall t) (initCall s) :=
    ⟨before.referent, before.cell, before.publicByte, before.allocated, before.target,
      before.source, before.tag, before.otherStores⟩
  exact Nested.site_retag opened apart

private theorem run_side {program : Program} {first next second third last : Source.Expr}
    {s s₁ s₂ s₃ final : Sparse.State} {p : Sparse.Place} {v : Sparse.Scalar}
    (one : LocalSteps (Step program) 4 (.inl first) s (.inl second) s₁)
    (two : LocalSteps (Step program) 4 (.inl second) s₁ (.inl third) s₂)
    (three : LocalSteps (Step program) 4 (.inl third) s₂ (.inl last) s₃)
    (permit : StablePermit p s₃)
    (unwound : LocalSteps (Step program) 6 (.inl last) (overwrite s₃ p.location v) (.inr (.val [])) final) :
    PoolSteps (Step program) (pool (.inl first, s) [.inl (seq (Callee.store p v) next)])
      (List.replicate 12 0 ++ [1] ++ List.replicate 6 0)
      (pool (.inr (.val []), final) [.inl (seq (.val [.poison]) next)]) := by
  have store := PhaseScheduler.Peer.store_step (program := program) v next permit.toPermit
  have write := (Entry.Scheduled.activation_step_iff ⟨_, _, store⟩).mpr store
  let before : Thread := .inl (seq (Callee.store p v) next)
  let after : Thread := .inl (seq (.val [.poison]) next)
  have oneRun := one.toPool (i := 0) (pool := pool (.inl first, s) [before]) rfl
  have twoRun := two.toPool (i := 0) (pool := pool (.inl second, s₁) [before]) rfl
  have threeRun := three.toPool (i := 0) (pool := pool (.inl third, s₂) [before]) rfl
  have lastRun := unwound.toPool (i := 0) (pool := pool (.inl last, overwrite s₃ p.location v) [after]) rfl
  have peerRun : Concurrent.PoolStep (Step program) (pool (.inl last, s₃) [before]) 1
      (pool (.inl last, overwrite s₃ p.location v) [after]) :=
    .run (i := 1) rfl write
  have tail := PoolSteps.cons peerRun lastRun
  have fromThird := Entry.Scheduled.Adequacy.append_steps threeRun tail
  have fromSecond := Entry.Scheduled.Adequacy.append_steps twoRun fromThird
  exact Entry.Scheduled.Adequacy.append_steps (is := List.replicate 4 0)
    (js := List.replicate 4 0 ++ (List.replicate 4 0 ++ (1 :: List.replicate 6 0))) oneRun fromSecond

theorem three_scopes {m : Model} {t s : Sparse.State} (held : Held m [] t s)
    {first second third : Reborrow} (site1 : first.Admitted m t s) (site2 : second.Admitted m t s)
    (site3 : third.Admitted m t s)
    (apart2 : second.location.1 ≠ first.location.1)
    (apart3 : third.location.1 ≠ second.location.1 ∧ third.location.1 ≠ first.location.1)
    {p : Sparse.Place} {v w : Sparse.Scalar} (sep : Separate m p)
    (peerApart : p.location.1 ≠ first.location.1 ∧ p.location.1 ≠ second.location.1 ∧ p.location.1 ≠ third.location.1)
    (values : m.scalarRel v w) (permitT : StablePermit p t) (permitS : StablePermit p s) :
    ThreeScopes m t s first second third p v w := by
  let a := first.fresh s
  let b := second.fresh (acquiredState a s)
  let c := third.fresh (acquiredState b (acquiredState a s))
  let rest := unwindExpr (.val []) [c, b, a]
  have away2 : Away second.location.1 [a] := by
    intro scope member
    cases List.mem_singleton.mp member
    exact apart2
  have away3 : Away third.location.1 [b, a] := by
    intro scope member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact apart3.1
    · exact apart3.2
  obtain ⟨oneT, oneS, one⟩ := push_script held site1 (by simp [Away])
    (pushExpr b (pushExpr c rest)) (pushExpr b (pushExpr c rest))
  obtain ⟨twoT, twoS, two⟩ := push_script one (keep_site site2 apart2) away2 (pushExpr c rest) (pushExpr c rest)
  obtain ⟨threeT, threeS, three⟩ :=
    push_script two (keep_site (keep_site site3 apart3.2) apart3.1) away3 rest rest
  have peer frame (permit : StablePermit p frame) :
      StablePermit p (acquiredState c (acquiredState b (acquiredState a frame))) :=
    permit_push peerApart.2.2 (permit_push peerApart.2.1 (permit_push peerApart.1 permit))
  obtain ⟨_, atT⟩ := (peer t permitT).allocated
  obtain ⟨_, atS⟩ := (peer s permitS).allocated
  have peerSite : PeerSite m [c, b, a] p := by
    refine ⟨sep, ?_⟩
    intro scope member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact peerApart.2.2
    · exact peerApart.2.1
    · exact peerApart.1
  have written := overwrite_held three peerSite values atT atS
  obtain ⟨unwindT, unwindS, final, _, ownersEq, released⟩ := unwind written (.val []) (.val [])
  exact ⟨run_side oneT twoT threeT (peer t permitT) unwindT,
    run_side oneS twoS threeS (peer s permitS) unwindS,
    three, written, final, ownersEq, released, by simp [unwindState, closed, overwrite], by simp [unwindState, closed, overwrite]⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
