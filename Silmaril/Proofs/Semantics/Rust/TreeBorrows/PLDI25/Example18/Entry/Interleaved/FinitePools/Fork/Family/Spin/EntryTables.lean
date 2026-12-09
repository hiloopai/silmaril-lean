module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
open OpenCall (Program Function callExpr)
open Concurrent (Reducible)

private theorem head_transport {program other : Program} {a b : Source.Expr}
    {s s' : Sparse.State} {children : List Source.Expr}
    (rule : Scheduled.Head program a s b s' children) :
    (∀ name arg (fn : Function), a = callExpr name arg →
      program name = some fn → other name = some fn) →
    Scheduled.Head other a s b s' children := by
  intro lookup
  rcases rule with rule | rule | rule
  · apply Or.inl
    cases rule with
    | alloc fresh absent => exact .alloc fresh absent
    | entry rule =>
      apply Allocation.Head.entry
      cases rule with
      | initCallIS => exact .initCallIS _
      | retagIS retag => exact .retagIS retag
      | copyBind copy => exact .copyBind copy
      | openCall rule =>
        apply Example18.Entry.Head.openCall
        cases rule with
        | write sz read tree write => exact .write sz read tree write
        | pure rule =>
          apply OpenCall.Head.pure
          cases rule with
          | letPS value => exact .letPS value
          | callPS found => exact .callPS (lookup _ _ _ rfl found)
          | refPS p => exact .refPS p
          | casePS index found => exact .casePS index found
  · exact .inr (.inl rule)
  · exact .inr (.inr rule)

theorem install_step {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (free : program "spin" = none) (edge : Scheduled.Step program s e next s') :
    Scheduled.Step (Readers.Loop.install program p v) s e next s' := by
  obtain ⟨out, ⟨k, a, b, rfl, rfl, rule⟩, rfl⟩ := edge
  refine ⟨_, ⟨k, a, b, rfl, rfl, head_transport rule ?_⟩, rfl⟩
  intro name arg fn _ found
  have apart : name ≠ "spin" := by
    intro eq
    rw [eq, free] at found
    cases found
  simpa [Readers.Loop.install, apart] using found

private theorem head_call_lookup {program : Program} {name : String} {arg : Source.Result}
    {b : Source.Expr} {s s' : Sparse.State}
    (rule : Scheduled.Head program (callExpr name arg) s b s' []) :
    ∃ fn, program name = some fn := by
  generalize shape : callExpr name arg = a at rule
  rcases rule with rule | (rule | rule) | rule
  · cases rule with
    | alloc => cases shape
    | entry rule =>
      cases rule with
      | initCallIS | retagIS => cases shape
      | copyBind rule => cases rule <;> cases shape
      | openCall rule =>
        cases rule with
        | write => cases shape
        | pure rule =>
          cases rule with
          | letPS | casePS | refPS => cases shape
          | @callPS other otherArg fn lookup =>
            have equal := Sparse.Scalar.function.inj
              (List.cons.inj (Expr.val.inj (Expr.call.inj shape).1)).1
            exact ⟨fn, equal.symm ▸ lookup⟩
  · cases rule with
    | letPS => cases shape
    | headImpure rule _ => cases rule <;> cases shape
  · cases rule with
    | letPS => cases shape
    | headImpure rule _ => cases rule; cases shape
  · cases rule with
    | copyBind rule => cases rule <;> cases shape
    | derefPS => cases shape

theorem remove_step_of_ready {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread} (free : program "spin" = none)
    (ready : Reducible (Scheduled.Step program) s e)
    (actual : Scheduled.Step (Readers.Loop.install program p v) s e next s') :
    Scheduled.Step program s e next s' := by
  obtain ⟨_, _, out₁, ⟨k₁, a₁, b₁, input₁, _, head₁⟩, _⟩ := ready
  obtain ⟨out, ⟨k, a, b, input, rfl, rule⟩, rfl⟩ := actual
  have atFocus := (Scheduled.focus_unique head₁ rule (input₁.symm.trans input)).2
  refine ⟨_, ⟨k, a, b, input, rfl, head_transport rule ?_⟩, rfl⟩
  intro name arg fn shape found
  have nameOk : name ≠ "spin" := by
    rintro rfl
    rw [atFocus, shape] at head₁
    obtain ⟨fn, lookup⟩ := head_call_lookup head₁
    rw [free] at lookup
    cases lookup
  simpa [Readers.Loop.install, nameOk] using found

theorem remove_step_of_continuation {m : PhaseScheduler.Model} {program : Program}
    {p : Sparse.Place} {v : Sparse.Scalar} {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (input : Scheduled.SourceContinuation m e)
    (actual : Scheduled.Step (Readers.Loop.install program p v) s e next s') :
    Scheduled.Step program s e next s' := by
  obtain ⟨out, ⟨k, a, b, rfl, rfl, rule⟩, rfl⟩ := actual
  refine ⟨_, ⟨k, a, b, rfl, rfl, head_transport rule ?_⟩, rfl⟩
  intro name arg fn eq found
  subst a
  have grammar := Scheduled.continuation_focus k rfl input
  have nameOk : name ≠ "spin" := by
    rintro rfl
    rcases grammar with ⟨bad, _⟩ | ⟨bad, _⟩
    · exact (by decide : ("spin" : String) ≠ "f") (Sparse.Scalar.function.inj (List.cons.inj (Expr.val.inj bad)).1)
    · exact (by decide : ("spin" : String) ≠ "g") (Sparse.Scalar.function.inj (List.cons.inj (Expr.val.inj bad)).1)
  simpa [Readers.Loop.install, nameOk] using found

theorem loop_tables {m : PhaseScheduler.Model} {site : Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Site}
    (programs : Programs m site) :
    Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tables (installed m site) site :=
  ⟨rfl, rfl, programs.values⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
