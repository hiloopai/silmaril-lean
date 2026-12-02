module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open PhaseScheduler (Model)
open OpenCall (seq)

/-- Store operands in a lexically scoped prefix. Literals carry the
two program values; variables are resolved by the enclosing reads. -/
inductive Operand where
  | literal (target source : Sparse.Scalar)
  | bound (name : String)

abbrev Bindings := String → Option Sparse.Scalar

@[expose] def Bindings.empty : Bindings := fun _ => none

@[expose] def Bindings.set (env : Bindings) (name : String) (value : Option Sparse.Scalar) : Bindings :=
  fun use => if use = name then value else env use

@[expose] def Bindings.Related (r : OpenCall.ScalarRel) (scope : List String) (t s : Bindings) : Prop :=
  ∀ x ∈ scope, ∃ v w, t x = some v ∧ s x = some w ∧ r v w

@[expose] def Operand.code (target : Bool) (env : Bindings) : Operand → Source.Expr
  | .literal v w => .val [if target then v else w]
  | .bound name => (env name).elim (.var name) (fun value => .val [value])

@[expose] def Operand.Certified (r : OpenCall.ScalarRel) (scope : List String) : Operand → Prop
  | .literal v w => r v w
  | .bound name => name ∈ scope

/-- A finite let/copy/store prefix. Each read binds within its body.
Each store names an operand and has a continuation. -/
inductive ScopedPrefix where
  | done
  | read (name : String) (place : Sparse.Place) (body : ScopedPrefix)
  | store (place : Sparse.Place) (value : Operand) (rest : ScopedPrefix)

@[expose] def ScopedPrefix.code (target : Bool) (env : Bindings) : ScopedPrefix → Source.Expr
  | .done => .val []
  | .read name place body => .letE (some name) (.copy (.place place)) (body.code target (env.set name none))
  | .store place value rest => seq (.write (.place place) (value.code target env)) (rest.code target env)

@[expose] def ScopedPrefix.Certified (r : OpenCall.ScalarRel) (fp : Footprint) (scope : List String) : ScopedPrefix → Prop
  | .done => True
  | .read name place body => place ∈ fp ∧ body.Certified r fp (name :: scope)
  | .store place value rest => place ∈ fp ∧ value.Certified r scope ∧ rest.Certified r fp scope

/-- A certificate for the residual syntax inside the outer sequencing let.
It retains the environment of previously bound scalars across selections. -/
inductive ScopedCode (r : OpenCall.ScalarRel) (fp : Footprint) : Source.Expr → Source.Expr → Prop where
  | run {body : ScopedPrefix} {scope envT envS} : body.Certified r fp scope → Bindings.Related r scope envT envS →
      ScopedCode r fp (body.code true envT) (body.code false envS)
  | loaded {name} {body : ScopedPrefix} {scope envT envS v w} :
      body.Certified r fp (name :: scope) → Bindings.Related r scope envT envS → r v w →
      ScopedCode r fp (.letE (some name) (.val [v]) (body.code true (envT.set name none)))
        (.letE (some name) (.val [w]) (body.code false (envS.set name none)))
  | discard {t s} : ScopedCode r fp t s → ScopedCode r fp (seq (.val [.poison]) t) (seq (.val [.poison]) s)

/-- One command in a finite prefix. A read can discard its byte or
supply it to a store in the same slot. -/
inductive PrefixOp where
  | read (place : Sparse.Place)
  | write (place : Sparse.Place) (target source : Sparse.Scalar)
  | readTo (src dst : Sparse.Place)
  | nested (body : ScopedPrefix)

/-- The binding scopes over the store expression. The rest of the prefix
and its fork stay outside the scope. -/
@[expose] def bindStore (dst : Sparse.Place) (rhs : Source.Expr) : Source.Expr :=
  .letE (some "loaded") rhs (.write (.place dst) (.var "loaded"))

abbrev AccessPrefix := List PrefixOp

@[expose] def AccessPrefix.code (target : Bool) : AccessPrefix → Source.Expr → Source.Expr
  | [], rest => rest
  | .read p :: ops, rest => seq (.copy (.place p)) (code target ops rest)
  | .write p v w :: ops, rest => seq (Callee.store p (if target then v else w)) (code target ops rest)
  | .readTo src dst :: ops, rest => seq (bindStore dst (.copy (.place src))) (code target ops rest)
  | .nested body :: ops, rest => seq (body.code target Bindings.empty) (code target ops rest)

@[expose] def AccessPrefix.Certified (r : OpenCall.ScalarRel) (fp : Footprint) : AccessPrefix → Prop
  | [] => True
  | .read p :: ops => p ∈ fp ∧ Certified r fp ops
  | .write p v w :: ops => p ∈ fp ∧ r v w ∧ Certified r fp ops
  | .readTo src dst :: ops => src ∈ fp ∧ dst ∈ fp ∧ Certified r fp ops
  | .nested body :: ops => body.Certified r fp [] ∧ Certified r fp ops

/-- Residual paired code en route to a specific fork. A loaded pair is
carried in the syntax and checked before substitution into the store. -/
inductive PrefixCode (r : OpenCall.ScalarRel) (fp : Footprint) (forkT forkS : Source.Expr) :
    Source.Expr → Source.Expr → Prop where
  | ready : PrefixCode r fp forkT forkS forkT forkS
  | read {p t s} : p ∈ fp → PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (.copy (.place p)) t) (seq (.copy (.place p)) s)
  | write {p v w t s} : p ∈ fp → r v w → PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (Callee.store p v) t) (seq (Callee.store p w) s)
  | bind {v w t s} : PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (.val [v]) t) (seq (.val [w]) s)
  | readTo {src dst t s} : src ∈ fp → dst ∈ fp → PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (bindStore dst (.copy (.place src))) t)
        (seq (bindStore dst (.copy (.place src))) s)
  | loaded {dst v w t s} : dst ∈ fp → r v w → PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (bindStore dst (.val [v])) t) (seq (bindStore dst (.val [w])) s)
  | nested {bodyT bodyS t s} : ScopedCode r fp bodyT bodyS → PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq bodyT t) (seq bodyS s)

/-- A finite fork plan with a script or another plan on either side.
A certified access prefix can precede any fork. -/
inductive Plan where
  | last (parent child : Footprint) (parentT parentS childT childS : Source.Expr)
  | spawn (parent : Footprint) (parentT parentS : Source.Expr) (child : Plan)
  | resume (parent : Plan) (child : Footprint) (childT childS : Source.Expr)
  | branch (parent child : Plan)
  | prefixed (ops : AccessPrefix) (tail : Plan)

structure CompiledPlan where
  fork : Family.Plan
  target : Source.Expr
  source : Source.Expr

@[expose] def CompiledPlan.ofFork (fork : Family.Plan) : CompiledPlan :=
  ⟨fork, seq (.fork fork.childT) fork.parentT, seq (.fork fork.childS) fork.parentS⟩

@[expose] def Plan.compile : Plan → CompiledPlan
  | .last parent child parentT parentS childT childS =>
    .ofFork ⟨parent, child, parentT, parentS, childT, childS⟩
  | .spawn parent parentT parentS child =>
    let c := child.compile
    .ofFork ⟨parent, c.fork.parent ++ c.fork.child, parentT, parentS, c.target, c.source⟩
  | .resume parent child childT childS =>
    let p := parent.compile
    .ofFork ⟨p.fork.parent ++ p.fork.child, child, p.target, p.source, childT, childS⟩
  | .branch parent child =>
    let p := parent.compile
    let c := child.compile
    .ofFork ⟨p.fork.parent ++ p.fork.child, c.fork.parent ++ c.fork.child,
      p.target, p.source, c.target, c.source⟩
  | .prefixed ops tail =>
    let c := tail.compile
    ⟨c.fork, ops.code true c.target, ops.code false c.source⟩

@[expose] def Plan.shallow (plan : Plan) : Family.Plan := plan.compile.fork
@[expose] def Plan.target (plan : Plan) : Source.Expr := plan.compile.target
@[expose] def Plan.source (plan : Plan) : Source.Expr := plan.compile.source

@[expose] def Plan.forkTarget (plan : Plan) : Source.Expr := (CompiledPlan.ofFork plan.shallow).target
@[expose] def Plan.forkSource (plan : Plan) : Source.Expr := (CompiledPlan.ofFork plan.shallow).source
@[expose] def Plan.footprint (plan : Plan) : Footprint := plan.shallow.parent ++ plan.shallow.child

@[expose] def Plan.parentNext : Plan → Option Plan
  | .last .. | .spawn .. => none
  | .resume parent _ _ _ | .branch parent _ => some parent
  | .prefixed _ tail => tail.parentNext

@[expose] def Plan.next : Plan → Option Plan
  | .last .. | .resume .. => none
  | .spawn _ _ _ child | .branch _ child => some child
  | .prefixed _ tail => tail.next

@[expose] def Plan.births : Plan → Nat
  | .last .. => 1
  | .spawn _ _ _ child => child.births + 1
  | .resume parent _ _ _ => parent.births + 1
  | .branch parent child => parent.births + child.births + 1
  | .prefixed _ tail => tail.births

/-- The fork leaves its poison to be discarded by the surrounding let. -/
@[expose] def Plan.discard (e : Source.Expr) : Source.Expr := seq (.val [.poison]) e

@[expose] def Plan.Separate (parent child : Footprint) : Prop :=
  ∀ {p q : Sparse.Place}, p ∈ parent → q ∈ child → p.location.1 ≠ q.location.1

/-- Each split separates the full footprints of the two continuations.
Each prefix is certified against its current, unsplit footprint. -/
@[expose] def Plan.Certified (r : OpenCall.ScalarRel) : Plan → Prop
  | .last parent child parentT parentS childT childS =>
    Script r parent parentT parentS ∧ Plan.Separate parent child ∧ Script r child childT childS
  | .spawn parent parentT parentS child =>
    Script r parent parentT parentS ∧ Plan.Separate parent child.footprint ∧ child.Certified r
  | .resume parent child childT childS =>
    parent.Certified r ∧ Plan.Separate parent.footprint child ∧ Script r child childT childS
  | .branch parent child =>
    parent.Certified r ∧ Plan.Separate parent.footprint child.footprint ∧ child.Certified r
  | .prefixed ops tail => ops.Certified r tail.footprint ∧ tail.Certified r

abbrev Plans := List (Option Plan)

/-- Only used to hide fork redexes in the existing no-fork proof view. -/
@[expose] def maskPlans (plans : Plans) : Family.Plans :=
  plans.map (Option.map Plan.shallow)

@[expose] def consume (plans : Plans) (j : Nat) (plan : Plan) : Plans :=
  plans.set j plan.parentNext ++ [plan.next]

/-- Include the certified descendants that have no physical slot yet. -/
@[expose] def remaining (plans : Plans) : Nat :=
  (plans.map fun p => (p.map Plan.births).getD 0).sum

/-- The current code stays live at the same slot until the certified fork.
The plan and its outstanding birth count are independent of prefix progress. -/
@[expose] def PendingCode (r : OpenCall.ScalarRel) (plan : Plan) (t s : Option Thread) : Prop :=
  ∃ eT eS, t = some (.inl eT) ∧ s = some (.inl eS) ∧
    PrefixCode r plan.footprint plan.forkTarget plan.forkSource eT eS

structure Pending (r : OpenCall.ScalarRel) (fs : List Footprint) (j : Nat) (plan : Plan) (t s : Pool) : Prop where
  certified : plan.Certified r
  footprint : fs[j]? = some plan.footprint
  code : PendingCode r plan t.threads[j + 1]? s.threads[j + 1]?

/-- The current heaps agree up to the scalar relation at every place
from which this pending prefix or its descendants may read. -/
structure FramedPending (r : OpenCall.ScalarRel) (fs : List Footprint) (j : Nat)
    (plan : Plan) (t s : Pool) : Prop extends Pending r fs j plan t s where
  publicByte : ∀ p ∈ plan.footprint, PublicAt r t.state.heap s.state.heap p.location

@[expose] def view (site : Site) (plans : Plans) (p : Pool) : Pool :=
  Family.mask (maskPlans plans) (park site p)

/-- The finite tree matcher may run with the legacy installed spin slot
or directly on a pool where the cyclic peers have all been parked. -/
@[expose] def parkFor (site : Option Site) (p : Pool) : Pool :=
  site.elim p (fun loop => park loop p)

@[expose] def viewFor (site : Option Site) (plans : Plans) (p : Pool) : Pool :=
  Family.mask (maskPlans plans) (parkFor site p)

@[expose] def installFor (site : Option Site) (program : OpenCall.Program) (target : Bool) : OpenCall.Program :=
  site.elim program (fun loop => Readers.Loop.install program loop.place (if target then loop.targetValue else loop.sourceValue))

@[expose] def runtime (m : Model) (site : Option Site) : Model :=
  { m with
    targetProgram := installFor site m.targetProgram true
    sourceProgram := installFor site m.sourceProgram false }

abbrev LoopPlace (site : Option Site) (fs : List Footprint) : Prop :=
  site.elim True (fun loop => fs[loop.peer]? = some [loop.place])

abbrev LoopOrdinary (site : Option Site) (plans : Plans) : Prop :=
  site.elim True (fun loop => plans[loop.peer]? = some none)

abbrev LoopCycle (site : Option Site) (t s : Pool) : Prop :=
  site.elim True (fun loop => Cycling loop t.threads[loop.peer + 1]? s.threads[loop.peer + 1]?)

structure RelatedFor (m : Model) (framedRel : List Footprint → Pool → Pool → Prop) (site : Option Site)
    (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  length : plans.length = fs.length
  framed : framedRel fs (viewFor site plans t) (viewFor site plans s)
  loopPlace : LoopPlace site fs
  loopOrdinary : LoopOrdinary site plans
  loop : LoopCycle site t s
  atPending : ∀ {j plan}, plans[j]? = some (some plan) → FramedPending m.scalarRel fs j plan t s

abbrev RelatedUsing (m : Model) (framedRel : List Footprint → Pool → Pool → Prop) (site : Site) :=
  RelatedFor m framedRel (some site)

abbrev Related (m : Model) := RelatedUsing m (Aliases.Related m)

structure InitialPeersFor (r : OpenCall.ScalarRel) (site : Option Site) (fs : List Footprint)
    (plans : Plans) (t s : Pool) : Prop where
  length : plans.length = fs.length
  frames : Frames r fs (viewFor site plans t) (viewFor site plans s)
  loopPlace : LoopPlace site fs
  loopOrdinary : LoopOrdinary site plans
  loop : LoopCycle site t s
  atPending : ∀ {j plan}, plans[j]? = some (some plan) → Pending r fs j plan t s

abbrev InitialPeers (r : OpenCall.ScalarRel) (site : Site) := InitialPeersFor r (some site)

open Spin.Entry (installed FrameTransport)
open PhaseScheduler.Peer.Adapter (physicalRank)

open PhaseScheduler (Slot)
open PhaseScheduler.Peer (Keeps StablePermit)
open PhaseScheduler.Peer.Adapter (Observes)

/-- Read the caller from the real slot zero and shared state. -/
@[expose] def Caller.At (phase : Slot → Slot → Prop) (t s : Pool) : Prop :=
  ∃ target source, t.threads[0]? = some target ∧ s.threads[0]? = some source ∧
    phase (target, t.state) (source, s.state)

abbrev AdmittedSites (admit : Sparse.Place → Prop) (fs : List Footprint) : Prop :=
  ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp → admit p

/-- The caller owns slot zero. It can take and match only slot-zero
selections. All peer sites admitted here retain their stable permits. -/
structure Caller (m : Model) (phase : Slot → Slot → Prop) (admit : Sparse.Place → Prop) : Prop where
  progress : ∀ {t s : Pool} {e : Source.Expr},
    Caller.At phase t s → Finite.Safe m.sourceProgram s → t.threads[0]? = some (.inl e) →
    ∃ next, Step m.targetProgram t 0 [] next
  step : ∀ {t s t' : Pool} {spawned : List Source.Expr},
    Caller.At phase t s → Finite.Safe m.sourceProgram s → Step m.targetProgram t 0 spawned t' →
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      Caller.At phase t' s' ∧ s'.threads.length = s.threads.length ∧
      (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      ∀ p, admit p → PhaseScheduler.Peer.Policy m p → StablePermit p t.state → StablePermit p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state
  overwrite : ∀ {t s : Slot} {p : Sparse.Place} {v w : Sparse.Scalar},
    phase t s → admit p → PhaseScheduler.Peer.Policy m p →
    StablePermit p t.2 → StablePermit p s.2 → m.scalarRel v w →
    phase (t.1, OpenCall.overwrite t.2 p.location v) (s.1, OpenCall.overwrite s.2 p.location w)
  returned : ∀ {t s : Pool} {v : Source.Result},
    Caller.At phase t s → t.threads[0]? = some (.inr v) →
    ∃ w, s.threads[0]? = some (.inr w) ∧ Observes m 0 t v s w

/-- Positive entry countdowns end at the parameterized caller phase. -/
inductive EntryPosition (m : Model) (phase : Slot → Slot → Prop) : Slot → Slot → Prop where
  | entry {n t s} : PrefixPairFor m phase (n + 1) t s → EntryPosition m phase t s
  | phase {t s} : phase t s → EntryPosition m phase t s

/-- The growing machinery supplies these peer frames and carries the
caller across replacements and appends. -/
structure CallerFrames (m : Model) (phase : Slot → Slot → Prop) (admit : Sparse.Place → Prop)
    (fs : List Footprint) (t s : Pool) : Prop where
  peers : Frames m.scalarRel fs t s
  caller : Caller.At phase t s
  sites : AdmittedSites admit fs

/-- The concrete heap effect and index update of a non-caller tree
selection. A prefix or ordinary store stays inside the selected ordinary
footprint. A birth splits that footprint and leaves both heaps unchanged. -/
inductive PeerChange (m : Model) (j : Nat) (fs : List Footprint) (plans : Plans)
    (t s : Sparse.State) : List Footprint → Plans → Sparse.State → Sparse.State → Prop where
  | ordinary {fp t' s'} : fs[j]? = some fp → PeerEffect m.scalarRel fp t s t' s' →
      PeerChange m j fs plans t s fs plans t' s'
  | birth {plan : Plan} : plans[j]? = some (some plan) → Split fs j plan.shallow.parent plan.shallow.child →
      PeerChange m j fs plans t s
        (splitFootprints fs j plan.shallow.parent plan.shallow.child) (consume plans j plan) t s

/-- The caller clauses operate on the input pools of the finite tree proof. -/
structure OperationsFor (m : Model) (site : Option Site) (framedRel : List Footprint → Pool → Pool → Prop) : Prop where
  transport : FrameTransport m framedRel
  loopTables : site.elim True (fun loop => Spin.Tables (installed m loop) loop)
  callerProgress : ∀ {fs plans t s e}, framedRel fs (viewFor site plans t) (viewFor site plans s) →
    Finite.Safe (runtime m site).sourceProgram s → t.threads[0]? = some (.inl e) →
    ∃ t', Step (runtime m site).targetProgram t 0 [] t'
  callerStep : ∀ {fs plans t s t' spawned},
    Policy m fs → framedRel fs (viewFor site plans t) (viewFor site plans s) →
    LoopCycle site t s → Finite.Safe (runtime m site).sourceProgram s →
    Step (runtime m site).targetProgram t 0 spawned t' →
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ n s', Finite.Steps (runtime m site).sourceProgram s (List.replicate n 0) s' ∧
        framedRel fs (viewFor site plans t') (viewFor site plans s') ∧ LoopCycle site t' s' ∧
        (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
        ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → ∀ {p : Sparse.Place}, p ∈ f →
          PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state
  returned : ∀ {fs t s i v}, framedRel fs t s → t.threads[i]? = some (.inr v) →
    ∃ w, s.threads[i]? = some (.inr w) ∧ PhaseScheduler.Peer.Adapter.Observes (runtime m site) i t v s w

abbrev Operations (m : Model) (site : Site) := OperationsFor m (some site)


open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes roundSchedule)

/-- The observations at a single pair of actual pools. Every returned
target slot uses the same source pool, including newly appended slots.
The live loop is still selectable while these returns are observed. -/
structure MatchedEndpointUsing (m : Model) (site : Site) (framedRel : List Footprint → Pool → Pool → Prop) (fs : List Footprint) (plans : Plans)
    (target source : Pool) : Prop where
  policy : Policy m fs
  related : RelatedUsing m framedRel site fs plans target source
  sourceSafe : Finite.Safe (installed m site).sourceProgram source
  targetProgress : ∀ {i e}, target.threads[i]? = some (.inl e) →
    ∃ spawned next, Step (installed m site).targetProgram target i spawned next
  returns : ∀ {i v}, target.threads[i]? = some (.inr v) →
    ∃ w, source.threads[i]? = some (.inr w) ∧ Observes (installed m site) i target v source w
  loopLive : activeAt target (site.peer + 1) ∧ activeAt source (site.peer + 1)

/-- Finite safety and per-slot observation, with fair-round transfer on
the same growing runtime. A return at target round `k` is still observable
at the corresponding target endpoint for source round `k`. -/
structure AdequacyUsing (m : Model) (site : Site) (framedRel : List Footprint → Pool → Pool → Prop) (plans : Plans) (target source : Pool) : Prop where
  finite : ∀ {schedule lastT}, Finite.Steps (installed m site).targetProgram target schedule lastT →
    ∃ matched fs' plans' lastS, MatchesSchedule schedule matched ∧
      Finite.Steps (installed m site).sourceProgram source matched lastS ∧
      lastT.threads.length + remaining plans' = target.threads.length + remaining plans ∧
      MatchedEndpointUsing m site framedRel fs' plans' lastT lastS
  fair : ∀ (run : Fair.Run (installed m site).targetProgram target), run.Fair →
    ∃ sourceRun : Fair.Run (installed m site).sourceProgram source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', (run.pool (index n)).threads.length + remaining plans' =
            target.threads.length + remaining plans ∧
          MatchedEndpointUsing m site framedRel fs' plans' (run.pool (index n)) (sourceRun.pool n)) ∧
        (∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n)) ∧
        ∀ {k i v}, (run.pool k).threads[i]? = some (.inr v) →
          ∃ w, (sourceRun.pool k).threads[i]? = some (.inr w) ∧
            Observes (installed m site) i (run.pool (index k)) v (sourceRun.pool k) w

abbrev MatchedEndpoint (m : Model) (site : Site) := MatchedEndpointUsing m site (Aliases.Related m)
abbrev Adequacy (m : Model) (site : Site) := AdequacyUsing m site (Aliases.Related m)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
