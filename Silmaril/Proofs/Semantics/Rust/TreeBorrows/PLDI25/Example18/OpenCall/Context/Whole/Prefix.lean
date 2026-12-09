module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Source (PrimStep Steps)

theorem caller_world {m : PhaseScheduler.Model} {t s : Sparse.State} (phase : Phase m t s) :
    CallerWorld m.targetProgram m.sourceProgram m.scalarRel t s :=
  ⟨m, rfl, rfl, rfl, phase⟩

/-- Lift the state interpretation while preserving all physical matches and ranks. -/
theorem widen_match {target source : Program} {inner outer : World} {obs : ResultRel}
    (includeWorld : ∀ {t s}, inner t s → outer t s)
    {budget rank : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (held : MatchAt target source inner obs budget rank a t b s) :
    MatchAt target source outer obs budget rank a t b s := by
  induction budget generalizing rank a b t s with
  | zero => exact includeWorld held
  | succ n ih =>
    obtain ⟨initial, result | moving⟩ := held
    · obtain ⟨v, w, count, next, atV, run, world, values⟩ := result
      exact ⟨includeWorld initial, .inl ⟨v, w, count, next, atV, run, includeWorld world, values⟩⟩
    · obtain ⟨running, step, matching⟩ := moving
      refine ⟨includeWorld initial, .inr ⟨running, step, ?_⟩⟩
      intro out next actual
      obtain ⟨count, r, b', s', run, smaller, residual⟩ := matching actual
      exact ⟨count, r, b', s', run, smaller, ih residual⟩

theorem prepend_prefix {target source : Program} {headT headS : Source.HeadRelation}
    {world : World} {obs : ResultRel}
    (liftT : ∀ {a b s t}, PrimStep headT a s b t [] → PrimStep (Entry.Scheduled.Head target) a s b t [])
    (liftS : ∀ {a b s t}, PrimStep headS a s b t [] → PrimStep (Entry.Scheduled.Head source) a s b t [])
    (unique : ∀ {a b c s t u}, PrimStep headT a s b t [] →
      PrimStep (Entry.Scheduled.Head target) a s c u [] → (b, t) = (c, u))
    {lastT lastS : Source.Expr} {finalT finalS : Sparse.State}
    (during : ∀ {n a b t s}, Steps headT n a t lastT finalT → Steps headS n b s lastS finalS → world t s)
    (finish : AtAll target source world obs lastT finalT lastS finalS)
    {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (plannedT : Steps headT n a t lastT finalT) (plannedS : Steps headS n b s lastS finalS) :
    AtAll target source world obs a t b s := by
  obtain ⟨rank, after⟩ := finish
  refine ⟨rank, fun budget => ?_⟩
  induction n generalizing a b t s budget with
  | zero =>
    obtain ⟨rfl, rfl⟩ := plannedT
    obtain ⟨rfl, rfl⟩ := plannedS
    exact after budget
  | succ n ih =>
    have held := during plannedT plannedS
    cases budget with
    | zero => exact held
    | succ budget =>
      obtain ⟨a', t', edgeT, remainderT⟩ := plannedT
      obtain ⟨b', s', edgeS, remainderS⟩ := plannedS
      have running := Entry.Scheduled.running_primitive (liftT edgeT)
      refine ⟨held, .inr ⟨running, ⟨a', t', liftT edgeT⟩, ?_⟩⟩
      intro out next actual
      cases unique edgeT actual
      exact ⟨1, rank, b', s', ⟨b', s', liftS edgeS, rfl, rfl⟩, nofun, ih remainderT remainderS budget⟩

theorem expression_trace {head : Source.HeadRelation} {leaf : OpenCall.LeafStep}
    (decode : ∀ {e : Source.Expr} {first : Thread} {t s : Sparse.State}, leaf t e first s →
      ∃ out, PrimStep head e t out s [] ∧ first = asThread out)
    {n : Nat} {first last : Thread} {t s : Sparse.State}
    (run : Concurrent.LocalSteps leaf n first t last s)
    {a b : Source.Expr} (input : first = asThread a) (output : last = asThread b) :
    Steps head n a t b s := by
  induction run generalizing a with
  | refl =>
    exact ⟨asThread_injective (input.symm.trans output), rfl⟩
  | @cons e next last state mid finish n edge _ ih =>
    have eq : a = e := by
      cases ready : a.toResult with
      | none => simpa [asThread, ready] using input.symm
      | some _ => simp [asThread, ready] at input
    subst a
    obtain ⟨out, head, nextEq⟩ := decode edge
    exact ⟨out, mid, head, ih nextEq output⟩

theorem activation_trace {program : Program} {cell : Sparse.Place} {loc : Location}
    {n : Nat} {first last : Thread} {t s : Sparse.State}
    (run : Concurrent.LocalSteps (Activation.TraceStep program cell loc) n first t last s)
    {a b : Source.Expr} (input : first = asThread a) (output : last = asThread b) :
    Steps (Activation.TraceHead program cell loc) n a t b s :=
  expression_trace (fun edge => edge) run input output

private theorem trace_head_scheduled {program : Program} {cell : Sparse.Place} {loc : Location}
    {e out : Source.Expr} {t s : Sparse.State} (step : Activation.TraceHead program cell loc e t out s []) :
    Entry.Scheduled.Head program e t out s [] := by
  cases step with
  | copy step => exact .inl (.entry (.copyBind step))
  | deref => exact .inr (.inr .derefPS)
  | write _ step => exact .inl (.entry (.openCall step))
  | bind ready => exact .inl (.entry (.openCall (.pure (.letPS ready))))

theorem trace_scheduled {program : Program} {cell : Sparse.Place} {loc : Location}
    {e out : Source.Expr} {t s : Sparse.State} (step : PrimStep (Activation.TraceHead program cell loc) e t out s []) :
    PrimStep (Entry.Scheduled.Head program) e t out s [] := by
  obtain ⟨k, a, b, input, output, rule⟩ := step
  exact ⟨k, a, b, input, output, trace_head_scheduled rule⟩

theorem trace_unique {program : Program} {cell : Sparse.Place} {loc : Location}
    {e a b : Source.Expr} {t s u : Sparse.State}
    (plan : PrimStep (Activation.TraceHead program cell loc) e t a s [])
    (actual : PrimStep (Entry.Scheduled.Head program) e t b u []) : (a, s) = (b, u) := by
  obtain ⟨k, redex, reduct, input, output, rule⟩ := plan
  cases rule with
  | copy step =>
    exact Entry.Scheduled.primitive_unique ⟨k, _, _, input, output, .entry (.copyBind step)⟩ actual
  | write _ step =>
    exact Entry.Scheduled.primitive_unique ⟨k, _, _, input, output, .entry (.openCall step)⟩ actual
  | bind ready =>
    exact Entry.Scheduled.primitive_unique ⟨k, _, _, input, output, .entry (.openCall (.pure (.letPS ready)))⟩ actual
  | @deref state l tag size =>
    obtain ⟨frames, atFocus, successor, current, final, step⟩ := actual
    have expected : Entry.Scheduled.Head program (.deref (.val [.pointer l tag]) size)
        t (.place ⟨l, tag, size⟩) t [] := .inr (.inr .derefPS)
    obtain ⟨rfl, rfl⟩ := Entry.Scheduled.focus_unique expected step (input.symm.trans current)
    rcases step with alloc | suffix | load
    · cases alloc with
      | entry part => cases part with
        | copyBind part => cases part
        | openCall part => cases part with
          | pure pure => cases pure
    · rcases suffix with first | second
      · cases first with
        | headImpure part _ => cases part
      · cases second with
        | headImpure part _ => cases part
    · cases load with
      | copyBind part => cases part
      | derefPS => simp only [output, final]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
