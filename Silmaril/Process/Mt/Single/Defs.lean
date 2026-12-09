module

public import Silmaril.Process.Mt.Refine.Defs

/-!
# From multithreaded process models to single-threaded processes

`Mt/Refine` gives arrows between user ISAs (`UIsa.Hom`) and between memory systems
(`MemSys.Hom`). This topic packages them as categories and functors, and states which
multithreaded models behave, on one thread, like the usual single-threaded process.

## The categories (`Mt/Single/Thms`)

* `FaultSys`: **transition systems with faults**. An arrow `FaultSys.Hom A B` is a simulation
  relation: each `A` step from related states is matched by zero or more `B` steps, and each `A` fault is
  a `B` fault. Identity is `Eq`, composition is relational composition.
* `IsaCat γ`: user ISAs with `UIsa.Hom`.
* `MtModel γ`: a **multithreaded process model**, a user ISA and a memory system. An arrow
  `MtModel.Hom A B` is an ISA arrow `u : A.U ⟶ B.U` and a memory-system arrow
  `h : MemSys.Hom (UIsa.Commits A.U) A.M B.M`, whose side condition is "the commit is one that
  `A.U`'s plain steps can produce". Any `MemSys.Hom Ok` with `A.U.PlainOk Ok` gives one
  (`MtModel.Hom.ofHom`), so `scTso` is an arrow `⟨U, sc⟩ ⟶ ⟨U, tso⟩` for `ScOk` ISAs.

## The functors (`Mt/Single/Thms`)

For a fixed primitive table `P`, base relation `base` and thread id `tid`:

* `MtModel.isa : MtModel γ ⥤ IsaCat γ` forgets the memory system.
* `IsaCat.solo : IsaCat γ ⥤ FaultSys` is the **single-threaded process** `SoloStep U P base tid`
  (one thread, one memory, no `clone`/`futex`); an ISA arrow induces a simulation by renaming.
* `MtModel.solo := MtModel.isa ⋙ IsaCat.solo`: the single-threaded process of a model, which
  depends on its ISA only.
* `MtModel.proc : MtModel γ ⥤ FaultSys` is the full multithreaded process `MtStep U M P base`,
  with the `CfgRel` simulations of `Mt/Refine`.
* `MtModel.single : MtModel γ ⥤ FaultSys` is the **restriction to singleton executions**: the
  configurations in which no thread other than `tid` exists (`OneThread`), and the `MtStep`s
  between them. Thread tables only grow, so this restriction is closed under the arrows.

## Restriction is not decomposition

`MtModel.single` **restricts** a model to executions with one thread. It does not
**decompose** an arbitrary many-thread run into single-thread runs. That needs a theory of
interference: a thread-modular logic (`Mt/Csl/Proc`, stated over `sc`) or race freedom
(`Mt/Drf/Proc`). No projection of that kind is claimed here; the one many-thread statement
here (`Mt/Single/Thms`: `csl_reflect`) is conditional on step and fault reflection
(`Reflects`) for the relation it is given. That hypothesis is stronger than, and not implied
by, `Task.drfSc`, which only recovers drained end states; along `CfgRel id scTso` it fails
even for race-free programs, since that relation needs empty store buffers.

## The one-thread SC class (`SoloSc`)

`SoloSc P base tid A` is the evidence that model `A`, restricted to thread `tid`, behaves as
the single-threaded SC process. It is a relation `R` between single-threaded configurations
and `A`'s configurations with explicit clauses:

* **scheduler**: related configurations have only thread `tid` (`OneThread`), so the
  nondeterministic scheduler has no choice of thread; the memory system's own silent steps
  (store-buffer flushes) are allowed and are matched by no single-threaded step;
* **forward steps**: each single-threaded step is matched by a run of `A`;
* **backward steps**, under the **thread-syscall** hypothesis `NoThreadSys` (the state requests
  no `clone` and no `futex`): each step of `A` is matched by single-threaded steps;
* **faults** agree;
* **observations**: thread `tid`'s view of memory, the ghost and the exit status agree always,
  and the full observation `MtCfg.obs` (status, shared memory, primitive state, ghost, mode bit)
  agrees whenever `tid` is synchronised (`MemSys.synced`). The backing memory is **not** asked to
  agree while writes are buffered.

Instances (`Mt/Single/Thms`):

* `SoloSc.sc`: `⟨U, sc⟩`, for every ISA, from `Mt/Thms` (`SoloRel`).
* `SoloSc.tso`: `⟨U, tso⟩`, for ISAs whose plain steps satisfy `ScOk` (exact write sets, the
  mapping list kept), and primitive tables whose preconditions read memory only through the
  mapping list (`PreRegions`; the standard table `Prim.table` qualifies, `PreRegions.table`).
  The relation (`TsoOne`) says that the single-threaded memory is `tid`'s **view**, the backing
  memory overlaid with `tid`'s store buffer, and that every other buffer is empty.
* `SoloSc.x86Tso`: the x86 ISA with extracted access lists, `⟨mtX X.withAcc, tso⟩`, for every
  environment `X` and `PreRegions` table; `ScOk` is `Mt/X86/Acc`'s `plainOk_scOk`.
  `x86_tso_safe_of_solo` specialises it to the standard primitives `Prim.table`.

With one thread, TSO's buffering is invisible: safety of the single-threaded process gives
safety of the one-thread TSO process (`tso_safe_of_solo`), the converse of `Mt/Refine`'s
pullback that fails for two threads (the store-buffering litmus test, `Mt/Drf/Litmus`).
-/

@[expose] public section

namespace Silmaril.Process.Mt

/-! ## Transition systems with faults -/

/-- A transition system with a fault predicate. -/
structure FaultSys where
  S : Type
  step : S → S → Prop
  fault : S → Prop

/-- **A simulation of `A` by `B`**: each `A` step from a related pair is matched by zero or more
`B` steps, and each `A` fault is a `B` fault. -/
structure FaultSys.Hom (A B : FaultSys) where
  R : A.S → B.S → Prop
  sim : ∀ {a a' b}, R a b → A.step a a' →
    ∃ b', Relation.ReflTransGen B.step b b' ∧ R a' b'
  fault : ∀ {a b}, R a b → A.fault a → B.fault b

/-! ## User ISAs as a category -/

/-- User ISAs over library ghost `γ`, as the objects of a category (arrows: `UIsa.Hom`). -/
def IsaCat (γ : Type) : Type 1 := UIsa γ

/-- The plain commits an ISA can produce: thread, access list, view before, view after. -/
def UIsa.Commits {γ : Type} (U : UIsa γ) : PlainCond :=
  fun t es m m' => ∃ s g s', U.step t s m g (.step s' es m')

/-! ## Multithreaded process models -/

/-- **A multithreaded process model**: a user ISA and a memory system. -/
structure MtModel (γ : Type) where
  U : UIsa γ
  M : MemSys

/-- **An arrow of models**: an ISA arrow, and a memory-system arrow for the commits the source
ISA can produce. -/
structure MtModel.Hom {γ : Type} (A B : MtModel γ) where
  u : UIsa.Hom A.U B.U
  h : MemSys.Hom (UIsa.Commits A.U) A.M B.M

/-- Only thread `tid` exists. -/
def OneThread {σ γ S : Type} (tid : Nat) (C : MtCfg σ γ S) : Prop :=
  ∀ t, t ≠ tid → C.th t = none

/-- Rename the thread state of a single-threaded configuration. -/
def SoloCfg.map {σ τ γ : Type} (f : σ → τ) (x : SoloCfg σ γ) : SoloCfg τ γ :=
  ⟨f x.st, x.mem, x.ps, x.g, x.status⟩

section
variable {γ : Type} (P : PrimTable γ) (base : Base γ) (tid : Nat)

/-- The multithreaded process of a model. -/
def MtModel.procSys (A : MtModel γ) : FaultSys :=
  ⟨MtCfg A.U.St γ A.M.S, MtStep A.U A.M P base, MtFault A.U A.M P⟩

/-- The multithreaded process of a model, **restricted to singleton executions**: only thread
`tid` exists. -/
def MtModel.singleSys (A : MtModel γ) : FaultSys :=
  ⟨{ C : MtCfg A.U.St γ A.M.S // OneThread tid C }, fun C C' => MtStep A.U A.M P base C.1 C'.1,
    fun C => MtFault A.U A.M P C.1⟩

/-- The single-threaded process of an ISA. -/
def soloSys (U : UIsa γ) : FaultSys :=
  ⟨SoloCfg U.St γ, SoloStep U P base tid, SoloFault U P tid⟩

/-! ## The one-thread SC class -/

/-- **Model `A` restricted to thread `tid` behaves as the single-threaded SC process**, through
the relation `R`. See the module docstring for the reading of each clause. -/
structure SoloSc (A : MtModel γ) where
  R : SoloCfg A.U.St γ → MtCfg A.U.St γ A.M.S → Prop
  /-- Scheduler: only thread `tid` exists. -/
  one : ∀ {x C}, R x C → OneThread tid C
  /-- Each single-threaded step is matched by a run of `A`. -/
  fwd : ∀ {x x' C}, R x C → SoloStep A.U P base tid x x' →
    ∃ C', MtReach A.U A.M P base C C' ∧ R x' C'
  /-- Each step of `A`, from a state requesting no `clone`/`futex`, has matching
  single-threaded steps (none, for the memory system's silent steps). -/
  bwd : ∀ {x C C'}, R x C → NoThreadSys A.U tid x → MtStep A.U A.M P base C C' →
    ∃ x', Relation.ReflTransGen (SoloStep A.U P base tid) x x' ∧ R x' C'
  /-- Faults agree. -/
  fault : ∀ {x C}, R x C → (MtFault A.U A.M P C ↔ SoloFault A.U P tid x)
  /-- Thread `tid`'s view, the ghost and the status agree. -/
  view : ∀ {x C}, R x C → A.M.view C.ms tid = x.mem ∧ C.g = x.g ∧ C.status = x.status
  /-- When `tid` is synchronised, the whole observation agrees. -/
  obs : ∀ {x C}, R x C → A.M.synced C.ms tid → C.obs A.M = (x.status, x.sh)

/-- The class of models whose one-thread restriction is the single-threaded SC process. -/
def SoloScClass (A : MtModel γ) : Prop := Nonempty (SoloSc P base tid A)

end

/-! ## The TSO instance: conditions and relation -/

/-- The primitives' preconditions read memory only through the mapping list (permissions), not
through its bytes. -/
def PreRegions {γ : Type} (P : PrimTable γ) : Prop :=
  ∀ p sp, P p = some sp → ∀ t args (sh sh' : Sh γ), sh'.mem.regions = sh.mem.regions →
    sh'.ps = sh.ps → sh'.g = sh.g → sh'.mt = sh.mt → (sp.pre t args sh ↔ sp.pre t args sh')

/-- The SC configuration that a TSO configuration shows thread `tid`: memory is the backing
memory overlaid with `tid`'s store buffer. -/
def MtCfg.flat {σ γ : Type} (tid : Nat) (D : MtCfg σ γ tso.S) : MtCfg σ γ sc.S :=
  ⟨D.th, overlay D.ms.mem (D.ms.buf tid), D.ps, D.g, D.mt, D.status⟩

/-- The SC configuration `C` is the TSO configuration `D` as thread `tid` sees it, and every
other store buffer is empty. -/
def TsoOne {σ γ : Type} (tid : Nat) (C : MtCfg σ γ sc.S) (D : MtCfg σ γ tso.S) : Prop :=
  C = D.flat tid ∧ ∀ t, t ≠ tid → D.ms.buf t = []

/-- The single-threaded process `x` and the TSO process `D`: `D`, as thread `tid` sees it, is
the one-thread SC process of `x` (`SoloRel`), and every other store buffer is empty. -/
def SoloTso {σ γ : Type} (tid : Nat) (x : SoloCfg σ γ) (D : MtCfg σ γ tso.S) : Prop :=
  ∃ C, SoloRel tid x C ∧ TsoOne tid C D

end Silmaril.Process.Mt
