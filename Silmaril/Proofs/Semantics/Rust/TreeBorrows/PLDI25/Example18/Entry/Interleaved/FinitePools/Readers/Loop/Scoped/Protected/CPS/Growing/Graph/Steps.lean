module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Basic
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
open OpenCall (Program ScalarRel seq overwrite)
open PhaseScheduler (Model runtimePool)
open PhaseScheduler.Peer (Separate)
open Concurrent (PoolSafe Reducible)
open Callee.Read (nestedBind AccessEffect)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)

private theorem result_pair {names : Helpers} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {a b : Source.Expr} {result : Source.Result}
    (body : Body names reads writes rel a b) (value : a.toResult = some result) :
    ∃ v w, a = .val [v] ∧ b = .val [w] ∧ rel v w := by
  cases body with
  | flat body => cases body <;> first | exact ⟨_, _, rfl, rfl, by assumption⟩ | cases value
  | _ => cases value

private theorem source_running {names : Helpers} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {a b : Source.Expr} (body : Body names reads writes rel a b) (running : a.toResult = none) :
    b.toResult = none := by
  cases body with
  | flat flat => cases flat <;> first | rfl | cases running
  | _ => rfl

private theorem ready_rhs {program : Program} {s : Sparse.State} {binder : Option String} {a k : Source.Expr}
    (ready : Reducible (Scheduled.Step program) s (.letE binder a k)) (running : a.toResult = none) :
    Reducible (Scheduled.Step program) s a := by
  obtain ⟨_, after, _, actual, _⟩ := ready
  have alternatives := (Source.prim_step_let_iff (Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.bounds program)
    binder a k _ s after []).mp actual
  rcases alternatives with ⟨result, impossible, _⟩ | ⟨out, _, step, _⟩
  · cases (running.symm.trans impossible)
  · exact ⟨asThread out, after, out, step, rfl⟩

private theorem loaded_guard {program : Program} {s : Sparse.State} {v : Sparse.Scalar} {zero one : Source.Expr}
    (ready : Reducible (Scheduled.Step program) s (.caseE (.val [v]) [zero, one])) :
    ∃ arm, Guard v arm := by
  obtain ⟨i, rfl, nonnegative, out, branch⟩ := Scheduled.case_ready ready
  have upper := (List.getElem?_eq_some_iff.mp branch).1
  change i.toNat < 2 at upper
  have index : i = 0 ∨ i = 1 := by omega
  rcases index with rfl | rfl
  · exact ⟨false, .zero⟩
  · exact ⟨true, .one⟩

private theorem branch_head {program : Program} {s : Sparse.State} {v : Sparse.Scalar} {arm : Bool}
    (guard : Guard v arm) (zero one : Source.Expr) :
    Source.PrimStep (Allocation.Head program) (.caseE (.val [v]) [zero, one]) s
      (if arm then one else zero) s [] := by
  cases guard
  · exact ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.casePS (by decide) rfl)))⟩
  · exact ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.casePS (by decide) rfl)))⟩

private theorem branch_copy {program : Program} {s : Sparse.State} {p : Sparse.Place} {v : Sparse.Scalar}
    (zero one : Source.Expr) (size : p.size = 1)
    (memory : Source.readMem s.heap p.location.1 p.location.2 p.size = some [v])
    (access : s.blocks.read s.calls p = some s.blocks) :
    Source.PrimStep (Allocation.Head program) (.caseE (.copy (.place p)) [zero, one]) s
      (.caseE (.val [v]) [zero, one]) s [] :=
  ⟨[.caseScrutinee [zero, one]], _, _, rfl, rfl,
    .entry (.copyBind (.copyPositive (by simp [size]) memory access))⟩

theorem prim {target source : Program} {names : Helpers} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables target source names reads writes rel)
    (world : StateRel rel view owners t s)
    (read : ReadSites reads view owners loc t s)
    (write : ∀ p, writes p → Callee.PublicStore view owners loc t s p)
    (body : Body names reads writes rel a b) (running : a.toResult = none)
    (sourceReady : Reducible (Scheduled.Step source) s b) :
    ∃ c d t' s', Source.PrimStep (Allocation.Head target) a t c t' [] ∧
      Source.PrimStep (Allocation.Head source) b s d s' [] ∧
      Body names reads writes rel c d ∧ AccessEffect writes rel t s t' s' := by
  induction body with
  | flat flat =>
    obtain ⟨c, d, t', s', et, es, rest, effect, _⟩ := body_plan (programT := target) (programS := source) (fun impossible => Bool.noConfusion impossible) world read write flat running
    exact ⟨c, d, t', s', et, es, .flat rest, effect⟩
  | invoke member args =>
    obtain ⟨ft, fs, ht, hs, pair⟩ := tables.installed member
    exact ⟨_, _, t, s, dispatch_head ht, dispatch_head hs, pair args, .pure⟩
  | @bind a b body ih =>
    cases ready : a.toResult with
    | none =>
      obtain ⟨c, d, t', s', et, es, after, effect⟩ := ih ready (ready_rhs sourceReady (source_running body ready))
      exact ⟨_, _, t', s', Source.prim_step_fill (.letRhs (some "nested") (.var "nested")) et,
        Source.prim_step_fill (.letRhs (some "nested") (.var "nested")) es, .bind after, effect⟩
    | some result =>
      obtain ⟨v, w, rfl, rfl, values⟩ := result_pair body ready
      exact ⟨_, _, t, s, child_return v, child_return w, .flat (.ret values), .pure⟩
  | @letResult name a b kT kS body templateT templateS continuation ih _ =>
    cases ready : a.toResult with
    | none =>
      obtain ⟨c, d, t', s', et, es, after, effect⟩ :=
        ih ready (ready_rhs sourceReady (source_running body ready))
      exact ⟨_, _, t', s', Source.prim_step_fill (.letRhs (some name) kT) et,
        Source.prim_step_fill (.letRhs (some name) kS) es, .letResult after templateT templateS continuation, effect⟩
    | some result =>
      obtain ⟨v, w, rfl, rfl, values⟩ := result_pair body ready
      exact ⟨_, _, t, s, bind_head, bind_head, continuation values, .pure⟩
  | @sequence a b kT kS body rest ih _ =>
    cases ready : a.toResult with
    | none =>
      obtain ⟨c, d, t', s', et, es, after, effect⟩ := ih ready (ready_rhs sourceReady (source_running body ready))
      exact ⟨_, _, t', s', Source.prim_step_fill (.letRhs none kT) et,
        Source.prim_step_fill (.letRhs none kS) es, .sequence after rest, effect⟩
    | some result =>
      obtain ⟨v, w, rfl, rfl, _⟩ := result_pair body ready
      exact ⟨kT, kS, t, s, bind_head (binder := none), bind_head (binder := none), rest, .pure⟩

  | @store p v w a b member values rest _ =>
    have permit := write p member
    exact ⟨_, _, _, _, store_head v permit.size permit.allocatedT permit.treeT,
      store_head w permit.size permit.allocatedS permit.treeS, .stored rest, .store member values⟩
  | stored rest _ =>
    exact ⟨_, _, t, s, bind_head (binder := none), bind_head (binder := none), rest, .pure⟩
  | @loadCase p t0 t1 s0 s1 member agrees z o _ _ =>
    obtain ⟨v, w, values, memT, memS, accessT, accessS⟩ := read_values world (read p member)
    have size := (read p member).store.size
    exact ⟨_, _, t, s, branch_copy t0 t1 size memT accessT, branch_copy s0 s1 size memS accessS,
      .loadedCase values agrees z o, .pure⟩
  | @loadedCase v w t0 t1 s0 s1 values agrees z o _ _ =>
    obtain ⟨choice, guardS⟩ := loaded_guard sourceReady
    have guardT := agrees values guardS
    refine ⟨_, _, t, s, branch_head guardT t0 t1, branch_head guardS s0 s1, ?_, .pure⟩
    cases choice
    · exact z
    · exact o

private def PostCode : Source.Expr → Prop
  | .initCall | .alloc _ | .retag .. => False
  | .letE _ a b | .write a b | .call a b => PostCode a ∧ PostCode b
  | .copy a | .deref a _ | .free a | .endCall a => PostCode a
  | .caseE guard [zero, one] => PostCode guard ∧ PostCode zero ∧ PostCode one
  | .val _ | .place _ | .var _ => True
  | _ => False

private theorem template_post {names : Helpers} {e : Source.Expr} (template : Template names e) :
    PostCode e := by
  induction template with
  | value | place | var => trivial
  | invoke _ => exact ⟨trivial, trivial⟩
  | copy _ ih => exact ih
  | write _ _ lhs rhs | letE _ _ lhs rhs => exact ⟨lhs, rhs⟩
  | caseE _ _ _ arg zero one => exact ⟨arg, zero, one⟩

private theorem value_code (arg : Source.Result) : PostCode arg.toExpr := by
  cases arg <;> trivial

private theorem flat_post {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {a b : Source.Expr} (body : Callee.Read.BodyUsing reads writes rel a b) :
    PostCode a ∧ PostCode b := by
  change Callee.Read.BodyAt reads writes rel false a b at body
  generalize eq : false = d at body
  induction body with
  | ret => exact ⟨trivial, trivial⟩
  | bind | last => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | read _ _ ih | discard _ _ ih | stored _ ih => exact ⟨⟨trivial, (ih eq).1⟩, ⟨trivial, (ih eq).2⟩⟩
  | store _ _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, (ih eq).1⟩, ⟨⟨trivial, trivial⟩, (ih eq).2⟩⟩
  | invoke | child => cases eq

private theorem body_post {names : Helpers} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {a b : Source.Expr} (body : Body names reads writes rel a b) :
    PostCode a ∧ PostCode b := by
  induction body with
  | flat body => exact flat_post body
  | invoke => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | bind _ ih => exact ⟨⟨ih.1, trivial⟩, ⟨ih.2, trivial⟩⟩
  | letResult _ target source _ ih _ => exact ⟨⟨ih.1, template_post target⟩, ⟨ih.2, template_post source⟩⟩
  | sequence _ _ ih next => exact ⟨⟨ih.1, next.1⟩, ⟨ih.2, next.2⟩⟩
  | store _ _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, ih.1⟩, ⟨⟨trivial, trivial⟩, ih.2⟩⟩
  | stored _ ih => exact ⟨⟨trivial, ih.1⟩, ⟨trivial, ih.2⟩⟩
  | loadCase _ _ _ _ ih0 ih1 | loadedCase _ _ _ _ ih0 ih1 =>
    exact ⟨⟨trivial, ih0.1, ih1.1⟩, ⟨trivial, ih0.2, ih1.2⟩⟩

private theorem focus_post (frames : List Source.Frame) {e : Source.Expr}
    (code : PostCode (Source.fill frames e)) : PostCode e := by
  induction frames generalizing e with
  | nil => exact code
  | cons frame frames ih =>
    have inside := ih code
    cases frame <;> simp only [Source.Frame.fill, PostCode] at inside
    case caseScrutinee branches =>
      rcases branches with _ | ⟨zero, _ | ⟨one, _ | ⟨_, _⟩⟩⟩
      all_goals first | exact inside.1 | exact False.elim inside
    all_goals first | exact inside | exact inside.1 | exact inside.2 | exact False.elim inside

private theorem post_coverage {program : Program} {s t : Sparse.State} {a : Source.Expr} {out : Thread}
    (code : PostCode a) (step : Scheduled.Step program s a out t) :
    Activation.Step program s a out t := by
  rcases Scheduled.step_coverage step with ordinary | ⟨⟨frames, redex, rfl, event⟩, _⟩
  · exact ordinary
  · have focus := focus_post frames code
    cases event <;> exact focus.elim

private theorem rest_post (m : Model) : PostCode m.restGT ∧ PostCode m.restGS :=
  by simp [PhaseScheduler.Model.restGT, PhaseScheduler.Model.restGS, OpenCall.afterG, seq, Example18.exit, PostCode]

theorem source_no_fork_focus {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {frames : List Source.Frame} {child : Source.Expr}
    (pending : Pending m reads names a b) :
    seq b m.restGS ≠ Source.fill frames (.fork child) := by
  intro eq
  have code : PostCode (seq b m.restGS) := by
    refine ⟨?_, (rest_post m).2⟩
    cases pending with
    | dispatch => exact ⟨trivial, value_code m.argGS⟩
    | body body => exact (body_post body).2
  exact focus_post frames (eq ▸ code)

theorem advance_effect {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (held : ActiveReaderUsing m reads t s)
    (pending : Pending m reads names a b)
    (sourceReady : Reducible (Scheduled.Step m.sourceProgram) s (seq b m.restGS)) :
    EffectAdvance m reads names a b t s := by
  have liftSteps {a b c d : Source.Expr} {t' s' : Sparse.State}
      (codeT : PostCode a) (codeS : PostCode b)
      (target : Source.PrimStep (Allocation.Head m.targetProgram) a t c t' [])
      (source : Source.PrimStep (Allocation.Head m.sourceProgram) b s d s' [])
      (after : ReaderNext (Pending m reads names) m.restGT m.restGS
        (asThread (seq c m.restGT)) (asThread (seq d m.restGS)))
      (effect : AccessEffect m.allowed m.scalarRel t s t' s') :
      EffectAdvance m reads names a b t s := by
    obtain ⟨step, unique⟩ := checked [.letRhs none m.restGT] target
    have stepS := (checked [.letRhs none m.restGS] source).1
    refine ⟨_, _, _, _, post_coverage ⟨codeT, (rest_post m).1⟩ step,
      fun actual => unique ((Scheduled.activation_step_iff ⟨_, _, actual⟩).mpr actual),
      post_coverage ⟨codeS, (rest_post m).2⟩ stepS, after, ?_, effect⟩
    cases effect with
    | pure => exact held
    | @store p v w allowed values =>
      let permit := held.held.world.writes p allowed
      obtain ⟨_, atT⟩ := Option.isSome_iff_exists.mp permit.allocatedT
      obtain ⟨_, atS⟩ := Option.isSome_iff_exists.mp permit.allocatedS
      exact overwrite_active_sites (separate p allowed) values atT atS held
  cases pending with
  | dispatch =>
    obtain ⟨_, _, lookupT, lookupS, body⟩ := entry
    exact liftSteps ⟨trivial, value_code m.argGT⟩ ⟨trivial, value_code m.argGS⟩ (dispatch_head lookupT) (dispatch_head lookupS) (.same (.body body)) .pure
  | @body a b body =>
    cases ready : a.toResult with
    | none =>
      obtain ⟨c, d, t', s', stepT, stepS, next, effect⟩ :=
        prim tables held.held.world.framed.related held.g held.held.world.writes body ready
          (ready_rhs sourceReady (source_running body ready))
      exact liftSteps (body_post body).1 (body_post body).2 stepT stepS (.same (.body next)) effect
    | some result =>
      obtain ⟨v, w, rfl, rfl, _⟩ := result_pair body ready
      have bind {program : Program} (state : Sparse.State) (value : Sparse.Scalar) (rest : Source.Expr) :
          Source.PrimStep (Allocation.Head program) (seq (.val [value]) rest) state rest state [] :=
        bind_head (binder := none)
      obtain ⟨step, unique⟩ := checked [] (bind (program := m.targetProgram) t v m.restGT)
      have stepS := (checked [] (bind (program := m.sourceProgram) s w m.restGS)).1
      refine ⟨_, _, t, s, post_coverage ⟨trivial, (rest_post m).1⟩ step,
        fun actual => unique ((Scheduled.activation_step_iff ⟨_, _, actual⟩).mpr actual),
        post_coverage ⟨trivial, (rest_post m).2⟩ stepS, ?_, held, .pure⟩
      exact .done

theorem advance {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (held : ActiveReaderUsing m reads t s)
    (pending : Pending m reads names a b)
    (sourceReady : Reducible (Scheduled.Step m.sourceProgram) s (seq b m.restGS)) :
    CallAdvance m (Pending m reads names) (ActiveReaderUsing m reads)
      m.restGT m.restGS a b t s := by
  obtain ⟨nextT, nextS, t', s', stepT, unique, stepS, next, frame, effect⟩ :=
    advance_effect tables entry separate held pending sourceReady
  refine ⟨nextT, nextS, t', s', stepT, unique, stepS, next, frame, ?_⟩
  cases effect with
  | pure => exact fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | @store p v w allowed values =>
    intro q policy
    have apart : q.location ≠ p.location := fun eq => policy.callees p allowed (congrArg Prod.fst eq)
    exact ⟨⟨by simp [overwrite, apart], rfl⟩, ⟨by simp [overwrite, apart], rfl⟩⟩

theorem tail_programs {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p)
    (zero : m.scalarRel (.integer 0) (.integer 0)) :
    CallSteps m (fun _ _ => False) (Pending m reads names) reads reads :=
  ⟨fun p h => (separate p h).protectedBlock, zero, .dispatch,
    fun _ impossible => impossible.elim, fun held pending ready => advance tables entry separate held pending ready⟩

theorem tail_caller {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p)
    (zero : m.scalarRel (.integer 0) (.integer 0)) :
    PhysicalCaller m (Tail m reads names) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) :=
  physical_caller (tail_programs tables entry separate zero)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
