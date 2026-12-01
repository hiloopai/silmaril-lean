module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryPeers
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append

import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Scoped

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site Cycling)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed Programs FrameTransport)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open OpenCall (Program seq overwrite)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (alias_transport)
open PhaseScheduler.Peer (StablePermit)

private theorem bind_in {program : Program} {s : Sparse.State} (frames : List Source.Frame)
    (binder : Option String) (values : Sparse.Value) (body : Source.Expr) :
    Source.PrimStep (Allocation.Head program) (Source.fill frames (.letE binder (.val values) body)) s
      (Source.fill frames (body.bindResult binder (.val values))) s [] :=
  ⟨frames, _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val values) rfl))⟩

theorem bind_primitive (program : Program) (s : Sparse.State) (v : Sparse.Scalar) (e : Source.Expr) :
    Source.PrimStep (Allocation.Head program) (seq (.val [v]) e) s e s [] :=
  bind_in [] none [v] e

private theorem copy_primitive {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} (frames : List Source.Frame) (permit : StablePermit p s)
    (heap : s.heap p.location = some v) :
    Source.PrimStep (Allocation.Head program) (Source.fill frames (.copy (.place p))) s
      (Source.fill frames (.val [v])) s [] := by
  obtain ⟨_, lookup, fixed⟩ := permit.fixedTree
  have read := Callee.Read.blocks_read_of_fixed_write permit.size lookup fixed
  have bytes : Source.readMem s.heap p.location.1 p.location.2 p.size = some [v] := by
    simp [permit.size, Source.readMem, heap]
  exact ⟨frames, _, _, rfl, rfl, .entry (.copyBind (.copyPositive (by simp [permit.size]) bytes read))⟩

private theorem read_primitive {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} (rest : Source.Expr) (permit : StablePermit p s)
    (heap : s.heap p.location = some v) :
    Source.PrimStep (Allocation.Head program) (seq (.copy (.place p)) rest) s (seq (.val [v]) rest) s [] :=
  copy_primitive [.letRhs none rest] permit heap

private theorem read_to_primitive {program : Program} {s : Sparse.State} {src dst : Sparse.Place}
    {v : Sparse.Scalar} (rest : Source.Expr) (permit : StablePermit src s)
    (heap : s.heap src.location = some v) :
    Source.PrimStep (Allocation.Head program) (seq (bindStore dst (.copy (.place src))) rest) s
      (seq (bindStore dst (.val [v])) rest) s [] :=
  copy_primitive [.letRhs (some "loaded") (.write (.place dst) (.var "loaded")), .letRhs none rest] permit heap

private theorem bind_store_primitive {program : Program} {s : Sparse.State}
    (dst : Sparse.Place) (v : Sparse.Scalar) (rest : Source.Expr) :
    Source.PrimStep (Allocation.Head program) (seq (bindStore dst (.val [v])) rest) s
      (seq (Callee.store dst v) rest) s [] := by
  refine ⟨[.letRhs none rest], _, _, rfl, ?_, .entry (.copyBind (.bind (r := .val [v]) rfl))⟩
  simp [Source.fill, Source.Frame.fill, Expr.bindResult, Expr.subst, Result.toExpr, seq, Callee.store]

private theorem write_in {program : Program} {s : Sparse.State} {p : Sparse.Place}
    (frames : List Source.Frame) (rest : Source.Expr) (v : Sparse.Scalar) (permit : StablePermit p s) :
    Source.PrimStep (Allocation.Head program) (Source.fill frames (seq (Callee.store p v) rest)) s
      (Source.fill frames (Plan.discard rest)) (overwrite s p.location v) [] := by
  obtain ⟨_, heap⟩ := permit.allocated
  obtain ⟨_, lookup, fixed⟩ := permit.fixedTree
  exact ⟨.letRhs none rest :: frames, _, _, rfl, rfl,
    .entry (.openCall (OpenCall.fixed_write permit.size heap lookup fixed))⟩

private theorem write_primitive {program : Program} {s : Sparse.State} {p : Sparse.Place}
    (rest : Source.Expr) (v : Sparse.Scalar) (permit : StablePermit p s) :
    Source.PrimStep (Allocation.Head program) (seq (Callee.store p v) rest) s
      (Plan.discard rest) (overwrite s p.location v) [] :=
  write_in [] rest v permit

theorem scheduled_primitive {program : Program} {s u : Sparse.State} {e out : Source.Expr}
    (step : Source.PrimStep (Allocation.Head program) e s out u []) :
    Scheduled.Step program s e (asThread out) u := by
  obtain ⟨k, f, g, input, output, rule⟩ := step
  exact ⟨_, ⟨k, f, g, input, output, Or.inl rule⟩, rfl⟩

theorem selected_primitive {program : Program} {p : Pool} {i : Nat} {e out : Source.Expr} {u : Sparse.State}
    (found : p.threads[i]? = some (.inl e))
    (step : Source.PrimStep (Allocation.Head program) e p.state out u []) :
    Step program p i [] (p.replace i (asThread out) u) :=
  empty_step_iff.mpr (.run found (scheduled_primitive step))

theorem selected_inv {program : Program} {p q : Pool} {i : Nat} {e out : Source.Expr} {u : Sparse.State}
    {spawned : List Source.Expr} (found : p.threads[i]? = some (.inl e))
    (known : Source.PrimStep (Allocation.Head program) e p.state out u [])
    (actual : Step program p i spawned q) : spawned = [] ∧ q = p.replace i (asThread out) u := by
  have empty := Finite.empty_of_ready found ⟨_, _, scheduled_primitive known⟩ actual
  subst spawned
  cases empty_step_iff.mp actual with
  | run selected one =>
    cases Sum.inl.inj (Option.some.inj (found.symm.trans selected))
    obtain ⟨_, edge, rfl⟩ := one
    cases Scheduled.primitive_unique known edge
    exact ⟨rfl, rfl⟩

theorem prefix_read_selected {program : Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar} (found : p.threads[i]? = some (.inl (seq (.copy (.place place)) rest)))
    (permit : StablePermit place p.state) (heap : p.state.heap place.location = some v) :
    Step program p i [] (p.replace i (.inl (seq (.val [v]) rest)) p.state) :=
  selected_primitive found (read_primitive rest permit heap)

theorem read_to_selected {program : Program} {p : Pool} {i : Nat} {src dst : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (seq (bindStore dst (.copy (.place src))) rest)))
    (permit : StablePermit src p.state) (heap : p.state.heap src.location = some v) :
    Step program p i [] (p.replace i (.inl (seq (bindStore dst (.val [v])) rest)) p.state) :=
  selected_primitive found (read_to_primitive rest permit heap)

theorem bind_store_selected {program : Program} {p : Pool} {i : Nat} {dst : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (seq (bindStore dst (.val [v])) rest))) :
    Step program p i [] (p.replace i (.inl (seq (Callee.store dst v) rest)) p.state) :=
  selected_primitive found (bind_store_primitive dst v rest)

theorem prefix_write_selected {program : Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar} (found : p.threads[i]? = some (.inl (seq (Callee.store place v) rest)))
    (permit : StablePermit place p.state) :
    Step program p i [] (p.replace i (.inl (Plan.discard rest)) (overwrite p.state place.location v)) :=
  selected_primitive found (write_primitive rest v permit)

theorem scoped_copy_selected {program : Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {name : String} {body rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (seq (.letE (some name) (.copy (.place place)) body) rest)))
    (permit : StablePermit place p.state) (heap : p.state.heap place.location = some v) :
    Step program p i [] (p.replace i (.inl (seq (.letE (some name) (.val [v]) body) rest)) p.state) :=
  selected_primitive found (copy_primitive [.letRhs (some name) body, .letRhs none rest] permit heap)

theorem scoped_bind_selected {program : Program} {p : Pool} {i : Nat}
    {binder : Option String} {body rest : Source.Expr} {values : Sparse.Value}
    (found : p.threads[i]? = some (.inl (seq (.letE binder (.val values) body) rest))) :
    Step program p i [] (p.replace i (.inl (seq (body.bindResult binder (.val values)) rest)) p.state) :=
  selected_primitive found (bind_in [.letRhs none rest] binder values body)

theorem scoped_write_selected {program : Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {body rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (seq (seq (Callee.store place v) body) rest)))
    (permit : StablePermit place p.state) :
    Step program p i [] (p.replace i (.inl (seq (Plan.discard body) rest)) (overwrite p.state place.location v)) :=
  selected_primitive found (write_in [.letRhs none rest] body v permit)

theorem scoped_finish_selected {program : Program} {p : Pool} {i : Nat} {rest : Source.Expr}
    (found : p.threads[i]? = some (.inl (seq (.val []) rest))) :
    Step program p i [] (p.replace i (asThread rest) p.state) :=
  selected_primitive found (bind_in [] none [] rest)

theorem prefix_running {r : OpenCall.ScalarRel} {plan : Plan} {eT eS : Source.Expr}
    (code : PrefixCode r plan.footprint plan.forkTarget plan.forkSource eT eS) :
    asThread eT = .inl eT ∧ asThread eS = .inl eS := by
  cases code <;> exact ⟨rfl, rfl⟩

private theorem scoped_edges {programT programS : Program} {t s : Sparse.State}
    {r : OpenCall.ScalarRel} {fp : Footprint} {forkT forkS eT eS restT restS : Source.Expr}
    (permitsT : Permits fp t) (permitsS : Permits fp s)
    (publicByte : ∀ p ∈ fp, PublicAt r t.heap s.heap p.location)
    (current : ScopedCode r fp eT eS) (tail : PrefixCode r fp forkT forkS restT restS) :
    ∃ nextT nextS stateT stateS,
      Source.PrimStep (Allocation.Head programT) (seq eT restT) t nextT stateT [] ∧
      Source.PrimStep (Allocation.Head programS) (seq eS restS) s nextS stateS [] ∧
      PrefixCode r fp forkT forkS nextT nextS ∧ PeerEffect r fp t s stateT stateS := by
  cases current with
  | @run code scope envT envS cert env =>
    cases code with
    | done => exact ⟨_, _, _, _, bind_in [] none [] restT, bind_in [] none [] restS, tail, .idle⟩
    | read name place body =>
      have readyT := permitsT place cert.1
      have readyS := permitsS place cert.1
      obtain ⟨v, atT⟩ := readyT.allocated
      obtain ⟨w, atS, values⟩ := publicByte place cert.1 v atT
      refine ⟨_, _, _, _, ?_, ?_, .nested (.loaded cert.2 env values) tail, .idle⟩
      · exact copy_primitive [.letRhs (some name) (body.code true (envT.set name none)), .letRhs none restT] readyT atT
      · exact copy_primitive [.letRhs (some name) (body.code false (envS.set name none)), .letRhs none restS] readyS atS
    | store place operand body =>
      obtain ⟨v, w, atT, atS, values⟩ := operand_values cert.2.1 env
      simp only [ScopedPrefix.code, atT, atS]
      exact ⟨_, _, _, _, write_in [.letRhs none restT] _ v (permitsT place cert.1),
        write_in [.letRhs none restS] _ w (permitsS place cert.1),
        .nested (.discard (.run cert.2.2 env)) tail, .store cert.1 values⟩
  | @loaded name body scope envT envS v w cert env values =>
    have edgeT := bind_in (program := programT) (s := t) [.letRhs none restT]
      (some name) [v] (body.code true (envT.set name none))
    have edgeS := bind_in (program := programS) (s := s) [.letRhs none restS]
      (some name) [w] (body.code false (envS.set name none))
    simp only [Source.fill, List.foldl_cons, List.foldl_nil, Source.Frame.fill, Expr.bindResult,
      Option.elim_some, scoped_substitute] at edgeT edgeS
    exact ⟨_, _, _, _, edgeT, edgeS, .nested (.run cert (bindings_extend env values)) tail, .idle⟩
  | discard body =>
    exact ⟨_, _, _, _, bind_in [.letRhs none restT] none [.poison] _,
      bind_in [.letRhs none restS] none [.poison] _, .nested body tail, .idle⟩

theorem pending_edges {m : PhaseScheduler.Model} {site : Option Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {plan : Plan} {eT eS : Source.Expr}
    (frames : Frames m.scalarRel fs (viewFor site plans t) (viewFor site plans s)) (cert : FramedPending m.scalarRel fs j plan t s)
    (code : PrefixCode m.scalarRel plan.footprint plan.forkTarget plan.forkSource eT eS) :
    (eT = plan.forkTarget ∧ eS = plan.forkSource) ∨
    ∃ nextT nextS stateT stateS,
      Source.PrimStep (Allocation.Head (runtime m site).targetProgram) eT t.state nextT stateT [] ∧
      Source.PrimStep (Allocation.Head (runtime m site).sourceProgram) eS s.state nextS stateS [] ∧
      PrefixCode m.scalarRel plan.footprint plan.forkTarget plan.forkSource nextT nextS ∧
      PeerEffect m.scalarRel plan.footprint t.state s.state stateT stateS := by
  obtain ⟨_, _, _, _, _, pt, ps⟩ := frames.atPeer cert.footprint
  simp only [viewFor_state] at pt ps
  cases code with
  | ready => exact .inl ⟨rfl, rfl⟩
  | read member tail =>
    have permitT := pt _ member
    have permitS := ps _ member
    obtain ⟨_, heapT⟩ := permitT.allocated
    obtain ⟨_, heapS⟩ := permitS.allocated
    exact .inr ⟨_, _, _, _, read_primitive _ permitT heapT, read_primitive _ permitS heapS, .bind tail, .idle⟩
  | write member values tail =>
    exact .inr ⟨_, _, _, _, write_primitive _ _ (pt _ member), write_primitive _ _ (ps _ member),
      .bind tail, .store member values⟩
  | bind tail => exact .inr ⟨_, _, _, _, bind_primitive .., bind_primitive .., tail, .idle⟩
  | readTo member destination tail =>
    have permitT := pt _ member
    have permitS := ps _ member
    obtain ⟨v, heapT⟩ := permitT.allocated
    obtain ⟨_, heapS, values⟩ := cert.publicByte _ member v heapT
    exact .inr ⟨_, _, _, _, read_to_primitive _ permitT heapT, read_to_primitive _ permitS heapS,
      .loaded destination values tail, .idle⟩
  | loaded destination values tail =>
    exact .inr ⟨_, _, _, _, bind_store_primitive .., bind_store_primitive .., .write destination values tail, .idle⟩
  | nested body tail => exact .inr (scoped_edges pt ps cert.publicByte body tail)

theorem pending_progress_for {m : PhaseScheduler.Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Option Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {plan : Plan} (transport : FrameTransport m framedRel) (rel : RelatedFor m framedRel site fs plans t s)
    (atPlan : plans[j]? = some (some plan)) : ∃ spawned t', Step (runtime m site).targetProgram t (j + 1) spawned t' := by
  obtain ⟨eT, eS, foundT, _, code⟩ := (rel.atPending atPlan).code
  rcases pending_edges (transport.frames rel.framed) (rel.atPending atPlan) code with ⟨rfl, rfl⟩ | ⟨_, _, _, _, target, _⟩
  · exact ⟨_, _, fork_selected foundT⟩
  · exact ⟨[], _, selected_primitive foundT target⟩

private theorem byte_effect {r : OpenCall.ScalarRel} {fp : Footprint} {t s t' s' : Sparse.State}
    {loc : Location} (effect : PeerEffect r fp t s t' s')
    (before : PublicAt r t.heap s.heap loc) : PublicAt r t'.heap s'.heap loc := by
  cases effect with
  | idle => exact before
  | @store v w p _ values =>
    by_cases eq : loc = p.location
    · intro value found
      simp [overwrite, eq] at found
      exact ⟨w, by simp [overwrite, eq], found ▸ values⟩
    · simpa [PublicAt, overwrite, eq] using before

theorem match_prefix_for {m : PhaseScheduler.Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Option Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} (transport : FrameTransport m framedRel) (policy : Policy m fs)
    (rel : RelatedFor m framedRel site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (runtime m site).targetProgram t (j + 1) [] t') :
    t'.threads.length = t.threads.length ∧
      ∃ s', Step (runtime m site).sourceProgram s (j + 1) [] s' ∧ RelatedFor m framedRel site fs plans t' s' ∧
        KeepsOthers fs (j + 1) t s t' s' ∧ PeerEffect m.scalarRel plan.footprint t.state s.state t'.state s'.state := by
  have cert := rel.atPending atPlan
  obtain ⟨eT, eS, foundT, foundS, code⟩ := cert.code
  rcases pending_edges (transport.frames rel.framed) cert code with ⟨rfl, rfl⟩ |
    ⟨nextT, nextS, stateT, stateS, edgeT, edgeS, next, effect⟩
  · cases (fork_selected_inv foundT actual).1
  · obtain ⟨_, rfl⟩ := selected_inv foundT edgeT actual
    have stepS := selected_primitive foundS edgeS
    let afterS := s.replace (j + 1) (asThread nextS) stateS
    have boundT := (List.getElem?_eq_some_iff.mp foundT).1
    have boundS := (List.getElem?_eq_some_iff.mp foundS).1
    have inView : PeerEffect m.scalarRel plan.footprint (viewFor site plans t).state
        (viewFor site plans s).state stateT stateS := by simpa only [viewFor_state] using effect
    obtain ⟨framed, kept⟩ := transport.effect policy rel.framed cert.footprint .done inView
    rw [← view_replace_pending site plans t atPlan rel.loopOrdinary boundT (asThread nextT) stateT,
      ← view_replace_pending site plans s atPlan rel.loopOrdinary boundS (asThread nextS) stateS] at framed
    have lookup {k : Nat} (other : k ≠ j + 1) :
        (t.replace (j + 1) (asThread nextT) stateT).threads[k]? = t.threads[k]? ∧
          afterS.threads[k]? = s.threads[k]? :=
      ⟨List.getElem?_set_ne other.symm, List.getElem?_set_ne other.symm⟩
    refine ⟨List.length_set, afterS, stepS,
      ⟨rel.length, framed, rel.loopPlace, rel.loopOrdinary, ?_, ?_⟩, ⟨fun _ => lookup, ?_⟩, effect⟩
    · cases site with
      | none => trivial
      | some loop =>
        have apart := not_loop rel.loopOrdinary atPlan loop rfl
        obtain ⟨keepT, keepS⟩ := lookup (fun eq => apart (Nat.succ.inj eq.symm))
        change Cycling loop _ _
        rw [keepT, keepS]
        exact rel.loop
    · intro k other found
      have old := rel.atPending found
      refine ⟨⟨old.certified, old.footprint, ?_⟩, fun p member => byte_effect effect (old.publicByte p member)⟩
      by_cases same : k = j
      · subst k
        cases Option.some.inj (Option.some.inj (found.symm.trans atPlan))
        obtain ⟨runT, runS⟩ := prefix_running next
        refine ⟨nextT, nextS, ?_, ?_, next⟩
        · exact (List.getElem?_set_self boundT).trans (congrArg some runT)
        · exact (List.getElem?_set_self boundS).trans (congrArg some runS)
      · have keeps := lookup (k := k + 1) (by omega)
        rw [keeps.1, keeps.2]
        exact old.code
    · intro k fp found apart p member
      simpa only [afterS, Concurrent.Pool.replace, viewFor_state] using kept.2 found apart member

theorem match_prefix {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} (programs : Programs m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (installed m site).targetProgram t (j + 1) [] t') :
    t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧ Related m site fs plans t' s' ∧
        KeepsOthers fs (j + 1) t s t' s' ∧ PeerEffect m.scalarRel plan.footprint t.state s.state t'.state s'.state :=
  match_prefix_for (alias_transport programs) policy rel atPlan actual

theorem match_prefix_steps {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} {schedule : List Nat}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (atPlan : plans[j]? = some (some plan)) (selected : ∀ i ∈ schedule, i = j + 1)
    (run : Concurrent.PoolSteps (Scheduled.Step (installed m site).targetProgram) t schedule t') :
    ∃ s', Concurrent.PoolSteps (Scheduled.Step (installed m site).sourceProgram) s schedule s' ∧
      Related m site fs plans t' s' := by
  induction run generalizing s with
  | refl => exact ⟨s, .refl, rel⟩
  | @cons _ _ _ i _ head _ ih =>
    have index := selected i List.mem_cons_self
    subst i
    obtain ⟨_, middle, edge, next, _, _⟩ := match_prefix programs policy rel atPlan (empty_step_iff.mpr head)
    obtain ⟨last, rest, final⟩ := ih next (fun k member => selected k (List.mem_cons_of_mem _ member))
    exact ⟨last, .cons (empty_step_iff.mp edge) rest, final⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
