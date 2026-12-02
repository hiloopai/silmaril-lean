module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Plans
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Discard
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Scoped
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Simulation
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.CallerEntry
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)
open OpenCall (overwrite)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes physicalRank roundSchedule)
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (initial model)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed Programs FrameTransport)

/-- A fork counts itself plus the complete parent and child subplans. -/
theorem births_split (plan : Plan) :
    plan.births = (plan.parentNext.map Plan.births).getD 0 + (plan.next.map Plan.births).getD 0 + 1 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.births_split plan

/-- A selected parent retains its continuation plan at the same cell. -/
theorem consume_parent {plans : Plans} {j : Nat} (plan : Plan) (bound : j < plans.length) :
    (consume plans j plan)[j]? = some plan.parentNext :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.consume_parent plan bound

/-- Spend exactly one outstanding birth while retaining both subplan budgets. -/
theorem consume_births {plans : Plans} {j : Nat} {plan : Plan} (found : plans[j]? = some (some plan)) :
    remaining (consume plans j plan) + 1 = remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.consume_births
    found

/-- The new cell contains the certified descendant, if any. -/
theorem consume_child (plans : Plans) (j : Nat) (plan : Plan) :
    (consume plans j plan)[plans.length]? = some plan.next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.consume_child
    plans j plan

/-- A certified prefix begins at its literal code and runs to the plan's fork. -/
theorem start_code {r : OpenCall.ScalarRel} {plan : Plan} (cert : plan.Certified r) :
    PrefixCode r plan.footprint plan.forkTarget plan.forkSource plan.target plan.source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.start_code cert

/-- Check the retained parent certificate under its actual poison discard. -/
theorem parent_certificate {r : OpenCall.ScalarRel} {fs : List Footprint} {j : Nat} {plan parent : Plan}
    {t s : Pool} (cert : plan.Certified r) (next : plan.parentNext = some parent)
    (footprint : fs[j]? = some plan.shallow.parent)
    (target : t.threads[j + 1]? = some (.inl (Plan.discard plan.shallow.parentT)))
    (source : s.threads[j + 1]? = some (.inl (Plan.discard plan.shallow.parentS))) :
    Pending r fs j parent t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.parent_certificate cert next footprint target source

/-- Transfer the descendant certificate to the fresh physical child at the actual birth. -/
theorem child_certificate {r : OpenCall.ScalarRel} {program : OpenCall.Program} {fs : List Footprint}
    {j : Nat} {plan child : Plan} {t s t' s' : Pool}
    (cert : plan.Certified r) (next : plan.next = some child)
    (length : t.threads.length = fs.length + 1)
    (birth : Family.Birth program (j + 1) plan.shallow t s t' s') :
    Pending r (splitFootprints fs j plan.shallow.parent plan.shallow.child) fs.length child t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.child_certificate
    cert next length birth

/-- Invert and match a physical birth, retaining both certified continuations. -/
theorem match_birth {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t')
    (nonempty : spawned ≠ []) :
    spawned = [plan.shallow.childT] ∧ Policy m (splitFootprints fs j plan.shallow.parent plan.shallow.child) ∧
      ∃ s', Family.Birth (installed m site).sourceProgram (j + 1) plan.shallow t s t' s' ∧
        Related m site (splitFootprints fs j plan.shallow.parent plan.shallow.child) (consume plans j plan) t' s' ∧
        remaining (consume plans j plan) + 1 = remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_birth
    policy rel atPlan actual nonempty

/-- Substitution of the copied byte updates the lexical bindings of the
compiled body, including when a later let shadows the same name. -/
theorem scoped_substitute (body : ScopedPrefix) (target : Bool) (env : Bindings)
    (name : String) (value : Sparse.Scalar) :
    (body.code target (env.set name none)).subst name (.val [value]) =
      body.code target (env.set name (some value)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.scoped_substitute body target env name value

/-- The scheduled read copies the actual allocated byte and leaves the
borrow tree and shared state unchanged. -/
theorem prefix_read_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (.copy (.place place)) rest)))
    (permit : PhaseScheduler.Peer.StablePermit place p.state) (heap : p.state.heap place.location = some v) :
    Step program p i [] (p.replace i (.inl (OpenCall.seq (.val [v]) rest)) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.prefix_read_selected found permit heap

/-- Copy the actual source byte under the named let for the store. -/
theorem read_to_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {src dst : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (bindStore dst (.copy (.place src))) rest)))
    (permit : PhaseScheduler.Peer.StablePermit src p.state) (heap : p.state.heap src.location = some v) :
    Step program p i [] (p.replace i (.inl (OpenCall.seq (bindStore dst (.val [v])) rest)) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.read_to_selected found permit heap

/-- Substitute the loaded byte in the store operand, with the continuation
and shared state outside the let unchanged. -/
theorem bind_store_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {dst : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (bindStore dst (.val [v])) rest))) :
    Step program p i [] (p.replace i (.inl (OpenCall.seq (Callee.store dst v) rest)) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.bind_store_selected found

/-- The scheduled store overwrites the admitted byte and yields poison. -/
theorem prefix_write_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (Callee.store place v) rest)))
    (permit : PhaseScheduler.Peer.StablePermit place p.state) :
    Step program p i [] (p.replace i (.inl (Plan.discard rest)) (OpenCall.overwrite p.state place.location v)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.prefix_write_selected found permit

/-- Discard a copied byte or a store result under the enclosing let. -/
theorem bind_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {e : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (.val [v]) e))) :
    Step program p i [] (p.replace i (asThread e) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.bind_selected found

/-- Copy in the right-hand side of a nested let on the physical pool. -/
theorem scoped_copy_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {name : String} {body rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (.letE (some name) (.copy (.place place)) body) rest)))
    (permit : StablePermit place p.state) (heap : p.state.heap place.location = some v) :
    Step program p i [] (p.replace i (.inl (OpenCall.seq (.letE (some name) (.val [v]) body) rest)) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.scoped_copy_selected found permit heap

/-- Execute the nested let and substitute its actual result into the body. -/
theorem scoped_bind_selected {program : OpenCall.Program} {p : Pool} {i : Nat}
    {binder : Option String} {body rest : Source.Expr} {values : Sparse.Value}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (.letE binder (.val values) body) rest))) :
    Step program p i [] (p.replace i (.inl (OpenCall.seq (body.bindResult binder (.val values)) rest)) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.scoped_bind_selected found

/-- Store the substituted scalar in the nested prefix. -/
theorem scoped_write_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {body rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (OpenCall.seq (Callee.store place v) body) rest)))
    (permit : StablePermit place p.state) :
    Step program p i [] (p.replace i (.inl (OpenCall.seq (Plan.discard body) rest)) (overwrite p.state place.location v)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.scoped_write_selected found permit

/-- Discard the completed nested prefix and resume its continuation. -/
theorem scoped_finish_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {rest : Source.Expr}
    (found : p.threads[i]? = some (.inl (OpenCall.seq (.val []) rest))) :
    Step program p i [] (p.replace i (asThread rest) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.scoped_finish_selected found

/-- Match an actual ordinary reduction in a pending slot. The policy and
birth budget stay fixed, and the physical unselected slots and frames are kept. -/
theorem match_prefix {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} (programs : Programs m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (installed m site).targetProgram t (j + 1) [] t') :
    t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧ Related m site fs plans t' s' ∧
        KeepsOthers fs (j + 1) t s t' s' ∧ PeerEffect m.scalarRel plan.footprint t.state s.state t'.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_prefix
    programs policy rel atPlan actual

/-- Replay a finite sequence of ordinary selections at the same pending
physical index. The plan list and every footprint stay fixed. -/
theorem match_prefix_steps {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} {schedule : List Nat}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (atPlan : plans[j]? = some (some plan)) (selected : ∀ i ∈ schedule, i = j + 1)
    (run : Concurrent.PoolSteps (Scheduled.Step (installed m site).targetProgram) t schedule t') :
    ∃ s', Concurrent.PoolSteps (Scheduled.Step (installed m site).sourceProgram) s schedule s' ∧
      Related m site fs plans t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_prefix_steps programs policy rel atPlan selected run

/-- The real poison discard enables the continuation at the original slot. -/
theorem discard_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {e : Source.Expr}
    (found : p.threads[i]? = some (.inl (Plan.discard e))) :
    Step program p i [] (p.replace i (asThread e) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.discard_selected found

/-- Match the pending parent's poison discard with one physical source step.
The slot, footprint, and plan list stay fixed, and the next fork is exposed. -/
theorem match_discard {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (target : t.threads[j + 1]? = some (.inl (Plan.discard plan.target)))
    (source : s.threads[j + 1]? = some (.inl (Plan.discard plan.source)))
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧ Related m site fs plans t' s' ∧
        (t'.threads[j + 1]? = some (.inl plan.target) ∧ s'.threads[j + 1]? = some (.inl plan.source)) ∧
        (t'.state = t.state ∧ s'.state = s.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_discard rel atPlan target source actual

/-- Initialize the finite forest and actual loop at literal aliased InitCall. -/
theorem literal_related {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {site : Site} {footprints : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (targetFree : programT "spin" = none) (sourceFree : programS "spin" = none)
    (values : scalarRel site.targetValue site.sourceValue)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (peers : InitialPeers scalarRel site footprints plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left → footprints[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m site ∧ Related m site footprints plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.literal_related
    related wfT wfS rootT rootS publicByte bound tables targetFree sourceFree values argsF argsG
    writes otherBlocks zeroRel peers publicPeers pairwise

/-- Slot zero matches with all peer bytes, borrow trees and fork certificates preserved. -/
theorem match_caller {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t 0 spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ n s', Finite.Steps (installed m site).sourceProgram s (List.replicate n 0) s' ∧
        Related m site fs plans t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
        ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → ∀ {p : Sparse.Place}, p ∈ f →
          PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_caller programs policy rel safe actual

/-- Match each actual selected step and conserve the length-plus-descendants budget. -/
theorem ranked_match_step {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (programs : Programs m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ranked_match_step
    programs policy rel safe actual

/-- Replay matched selections in their original physical positions through a finite mixed schedule. -/
theorem match_steps {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (run : Finite.Steps (installed m site).targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps (installed m site).sourceProgram s matched s' ∧ Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_steps
    programs policy rel safe run

/-- Transfer reachable safety and return observations on the growing pools. -/
theorem adequacy {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : Finite.Adequacy (installed m site) t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.adequacy
    programs policy rel safe

/-- Transfer actual fair rounds under reachable physical source safety. -/
theorem match_rounds {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (target : Fair.Run (installed m site).targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run (installed m site).sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_rounds
    programs policy rel safe target fair

/-- Package simultaneous finite return observations, actual target
progress and ranked fair transfer for already related physical pools. -/
theorem adequacy_of_related {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : Adequacy m site plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.adequacy_of_related programs policy rel safe

/-- Every live target index in every reachable physical pool has a step. -/
theorem Adequacy.targetSafe {m : Model} {site : Site} {plans : Plans} {t s : Pool}
    (adequate : Adequacy m site plans t s) : Finite.Safe (installed m site).targetProgram t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.target_safe adequate

/-- Safety, per-slot returns and fair transfer from literal aliased
InitCall. Safety is taken on the installed, append-capable source pool. -/
theorem literal_adequacy {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {site : Site} {footprints : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (targetFree : programT "spin" = none) (sourceFree : programS "spin" = none)
    (values : scalarRel site.targetValue site.sourceValue)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (peers : InitialPeers scalarRel site footprints plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left → footprints[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (safe : Finite.Safe (Readers.Loop.install programS site.place site.sourceValue)
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Programs m site ∧ Adequacy m site plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.literal_adequacy related wfT wfS rootT rootS publicByte bound tables
    targetFree sourceFree values argsF argsG writes otherBlocks zeroRel peers publicPeers pairwise safe

/-- Match any actual selection using the shared tree transitions and the supplied physical caller. -/
theorem ranked_match_step_for_keeps {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (ops : Operations m site framedRel) (policy : Policy m fs)
    (rel : RelatedUsing m framedRel site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) ∧
      ∀ {k : Nat}, k + 1 ≠ i → k < fs.length → fs'[k]? = fs[k]? ∧ plans'[k]? = plans[k]? :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ranked_match_step_for_keeps ops policy rel safe actual

theorem ranked_match_step_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (ops : Operations m site framedRel) (policy : Policy m fs)
    (rel : RelatedUsing m framedRel site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ranked_match_step_for ops policy rel safe actual

/-- Match finite physical schedules with the cumulative outstanding-birth bound. -/
theorem match_steps_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (run : Finite.Steps (installed m site).targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps (installed m site).sourceProgram s matched s' ∧ Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_steps_for ops policy rel safe run

/-- Every live physical slot in a related pair can take a target step. -/
theorem progress_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (ops : Operations m site framedRel) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Step (installed m site).targetProgram t i spawned next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.progress_for ops rel safe found

/-- Observe the returned physical slot using the paired endpoint. -/
theorem returns_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {i : Nat} {v : Source.Result} (ops : Operations m site framedRel) (rel : RelatedUsing m framedRel site fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes (installed m site) i t v s w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.returns_for ops rel found

/-- Match a physical non-caller tree selection and expose its certified memory effect and footprint update. -/
theorem match_peer_effect {m : Model} {framedRel : List Footprint → Pool → Pool → Prop}
    {fs : List Footprint} {plans : Plans} {t s t' : Pool} {j : Nat} {spawned : List Source.Expr}
    (transport : FrameTransport m framedRel) (policy : Policy m fs)
    (rel : RelatedFor m framedRel none fs plans t s)
    (actual : Step m.targetProgram t (j + 1) spawned t') :
    ∃ sourceSpawned fs' plans' s', Step m.sourceProgram s (j + 1) sourceSpawned s' ∧
      Policy m fs' ∧ RelatedFor m framedRel none fs' plans' t' s' ∧
      PeerChange m j fs plans t.state s.state fs' plans' t'.state s'.state ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.match_peer_effect transport policy rel actual

/-- Match a tree selection with or without the designated legacy spin slot. -/
theorem ranked_match_step_in {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Option Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (ops : OperationsFor m site framedRel) (policy : Policy m fs)
    (rel : RelatedFor m framedRel site fs plans t s) (safe : Finite.Safe (runtime m site).sourceProgram s)
    (actual : Step (runtime m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (runtime m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ RelatedFor m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) ∧
      ∀ {k : Nat}, k + 1 ≠ i → k < fs.length → fs'[k]? = fs[k]? ∧ plans'[k]? = plans[k]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ranked_match_step_in ops policy rel safe actual

/-- Derive physical progress at a visible caller or peer selection. -/
theorem progress_in {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Option Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (ops : OperationsFor m site framedRel) (rel : RelatedFor m framedRel site fs plans t s)
    (safe : Finite.Safe (runtime m site).sourceProgram s) (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Step (runtime m site).targetProgram t i spawned next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.progress_in ops rel safe found

/-- Observe a return at its original index and shared state. -/
theorem returns_in {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Option Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {i : Nat} {v : Source.Result} (ops : OperationsFor m site framedRel) (rel : RelatedFor m framedRel site fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes (runtime m site) i t v s w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.returns_in ops rel found

/-- A return stays observable at the same index in each later physical round. -/
theorem round_return {program : OpenCall.Program} {start : Pool} (run : Fair.Run program start)
    {k n i : Nat} {v : Source.Result} (before : k ≤ n) (returned : (run.pool k).threads[i]? = some (.inr v)) :
    (run.pool n).threads[i]? = some (.inr v) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.round_return run before returned

/-- Apply the existing growing-tree adequacy and fair-round proof to the supplied caller. -/
theorem adequacy_using {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : AdequacyUsing m site framedRel plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.adequacy_using ops policy rel safe

/-- Obtain target safety on the original growing runtime. -/
theorem target_safe_using {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {plans : Plans} {t s : Pool}
    (adequate : AdequacyUsing m site framedRel plans t s) : Finite.Safe (installed m site).targetProgram t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.target_safe_using adequate


open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Slot)

/-- A positive peer append preserves the existing caller and shared states. -/
theorem caller_at_append {phase : Slot → Slot → Prop} {t s : Pool} {j : Nat} {pt ps : Thread}
    {ct cs : List Source.Expr} (caller : Caller.At phase t s) :
    Caller.At phase (replaceAndAppend t (j + 1) pt t.state ct) (replaceAndAppend s (j + 1) ps s.state cs) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.caller_at_append caller

/-- The finite tree view retains the caller lookup and shared states. -/
theorem caller_at_view {phase : Slot → Slot → Prop} (site : Option Site) (plans : Plans) (t s : Pool) :
    Caller.At phase (viewFor site plans t) (viewFor site plans s) ↔ Caller.At phase t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.caller_at_view site plans t s

/-- Derive tree operations from the caller and the existing peer frame proofs. -/
theorem caller_operations {m : Model} {site : Option Site} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (caller : Caller (runtime m site) phase admit)
    (tables : site.elim True (fun loop => Family.Spin.Tables (installed m loop) loop)) :
    OperationsFor m site (CallerFrames (runtime m site) phase admit) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.caller_operations caller tables

/-- Attach the initial caller, peer frames and pending certificates at their physical indices. -/
theorem assemble_initial {m : Model} {site : Option Site} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s : Pool}
    (peers : InitialPeersFor m.scalarRel site fs plans t s) (caller : Caller.At phase t s) (sites : AdmittedSites admit fs)
    (bytes : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      PublicAt m.scalarRel t.state.heap s.state.heap p.location) :
    RelatedFor m (CallerFrames (runtime m site) phase admit) site fs plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.assemble_initial peers caller sites bytes

/-- Keep a positive entry prefix or expose the continuation at zero. -/
theorem entry_position_of_prefix {m : Model} {phase : Slot → Slot → Prop}
    {t s : Slot} {n : Nat} (pre : PrefixPairFor m phase n t s) :
    EntryPosition m phase t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.entry_position_of_prefix pre

/-- Extend any phase caller with selected literal-prefix matching and peer transport. -/
theorem caller_with_entry {m : Model} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (caller : Caller m phase admit) : Caller m (EntryPosition m phase) admit :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.caller_with_entry caller

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
