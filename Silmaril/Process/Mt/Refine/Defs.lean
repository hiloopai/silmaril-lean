module

public import Silmaril.Process.Mt.Defs

/-!
# Refinement morphisms between multithreaded process models

The process model `MtStep U M P base` is generic in a user ISA `U` and a memory system `M`.
This file adds arrows between ISAs and between memory systems; `Mt/Refine/Thms` proves that a
pair of them induces a simulation of the process models, so safety pulls back along it.

## Orientation

Every arrow here points from the **stricter** model (fewer behaviours) to the **more permissive**
one (more behaviours): `A ⟶ B` means each step of `A` is matched by steps of `B` from related
states, and each fault of `A` is a fault of `B`. Hence a safety property proved of `B` holds of
`A` (`Mt/Refine/Thms`: `safe_pullback`). The converse direction, *reflection* (a property of `A`
holds of `B`), is **not** a consequence of an arrow; it needs the separate hypotheses of
`Reflects`.

* `UIsa.Hom U V`: a map of thread states `f`, such that every outcome of `U` is, after
  renaming states by `f`, an outcome of `V` from the same memory and ghost. The ghost and
  `ended` are kept. The laws (`UIsa.Hom.id`, `UIsa.Hom.comp`) hold definitionally.
* `MemSys.Hom Ok M N`: a simulation relation `R` between memory-system states that keeps every
  thread's view and the shared memory, is preserved by `put`, maps `synced` forward, and matches
  `M`'s plain commits and silent steps by `N`'s commit followed by silent steps. The plain-commit
  clause is only required for commits satisfying `Ok` (thread, access list, view before, view
  after); `UIsa.PlainOk Ok U` asks the ISA's plain steps to satisfy it. `Ok := ⊤` (`OkAll`) for
  an unconditional arrow. Composition conjoins the side conditions (`MemSys.Hom.comp`).
* `CfgRel u h`: the induced relation on process configurations: thread-table states renamed
  through `u.f`, memory-system states related by `h.R`, and the primitive state, ghost, mode bit and
  exit status equal. The **observation** `MtCfg.obs` (exit status and shared state as the
  kernel and primitives see it) is equal on related configurations.

The primitive table `P` and the base syscall relation `base` are fixed along the arrows: the
fault predicate `MtFault` quantifies over the primitives' preconditions, so changing `P` is a
different kind of arrow (not given here).

## Instances

* `MemSys.Hom.id`, `UIsa.Hom.id`.
* **`scTso : MemSys.Hom ScOk sc tso`**: x86-TSO simulates sequential consistency, with all store
  buffers empty, under `ScOk`: a plain step keeps the mapping list, and its write set (bytes
  read after the step) replayed onto the memory before the step yields the memory after it.
  The plain step is matched by TSO's buffered commit followed by flushing that thread's buffer.
  `ScOk` is a condition on the **ISA's** access lists, not on the program: it is what
  `Drf/Proc`'s `EvLocal` (exact write sets) gives for steps whose writes do not overlap in a
  conflicting way. For the x86 ISA it is proved, with the access lists of `X86.accOf`:
  `Mt/X86/Acc/Thms` (`plainOk_scOk`, `tso_safe_sc_x86`).

So `tso` is the permissive model and `sc` the strict one: safety of the TSO process pulls back
to the SC process. The converse is false without race freedom (the store-buffering litmus test
of `Mt/Drf/Litmus`); that is the DRF-SC bridge (`Drf/Proc`: `Task.drfSc`).

## The single-threaded view

`SoloRel` (in `Mt/Defs`) already relates the single-threaded process to the one-thread SC
process, with a forward simulation that needs no hypothesis (`Mt/Thms`: `reach_solo`). The
one-thread **SC condition** is exactly `SoloRel tid x C` (one thread `tid`, memory system `sc`,
mode bit off, status and ghost equal): with one thread there is no scheduling choice beyond
the thread's own nondeterminism, and the observation is the memory, primitive state, ghost and
status. Composing with the arrows here (`Mt/Refine/Thms`: `solo_safe`) pulls safety of any
permissive multithreaded model back to the single-threaded process.

## Open (not stated as tasks here)

* Reflection along `scTso` (`Reflects` for `CfgRel id scTso`: every TSO step and fault from a
  related pair is matched on the SC side) is false in general, and stays false for race-free
  programs: `ScTsoR` asks for empty buffers, which one buffered store breaks. It is **not**
  `Task.drfSc` (`Drf/Proc`), which only asks that a TSO run ending with every buffer drained
  ends in a configuration SC reaches; it says nothing about faults or undrained
  configurations. Transferring `Csl/Proc`'s SC adequacy to TSO through `safe_reflect` needs
  `Reflects` for some other relation (one that installs buffered writes, for example).
* `Mt/Single` packages these arrows as a category of models with functors to transition
  systems: the single-threaded process (through the ISA), the multithreaded process, and its
  restriction to singleton executions, plus the class of models whose one-thread restriction
  is the single-threaded SC process (instances `sc`, and `tso` under `ScOk`). Decomposing runs
  of more than one thread is a different statement: it needs interference or race-freedom
  hypotheses (`Csl/Proc` over `sc`; for `tso`, step and fault reflection along a suitable
  relation, which is stronger than `Task.drfSc`'s drained end-state statement).
-/

@[expose] public section

namespace Silmaril.Process.Mt

open Silmaril.X86.MemEvent (Event)

/-! ## Renaming thread states -/

/-- Rename the thread states of an outcome. -/
def UOut.map {σ τ γ : Type} (f : σ → τ) : UOut σ γ → UOut τ γ
  | .step s es m => .step (f s) es m
  | .lib s m g => .lib (f s) m g
  | .sys nr args k ch => .sys nr args (f ∘ k) (f ch)
  | .prim p args k => .prim p args (f ∘ k)
  | .stop => .stop

/-- Rename the thread state of a scheduling state. -/
def TSt.map {σ τ : Type} (f : σ → τ) : TSt σ → TSt τ
  | .run s => .run (f s)
  | .wait a k => .wait a (f ∘ k)
  | .exited => .exited

/-- Rename the thread state of a thread record. -/
def TRec.map {σ τ : Type} (f : σ → τ) (r : TRec σ) : TRec τ := ⟨r.st.map f, r.ctid⟩

/-- Rename the thread states of a thread table. -/
def mapTh {σ τ : Type} (f : σ → τ) (th : Nat → Option (TRec σ)) : Nat → Option (TRec τ) :=
  fun t => (th t).map (TRec.map f)

/-! ## ISA arrows -/

/-- **An ISA arrow `U ⟶ V`**: `V` can do, from renamed states, whatever `U` does. -/
structure UIsa.Hom {γ : Type} (U V : UIsa γ) where
  f : U.St → V.St
  step : ∀ {t s m g o}, U.step t s m g o → V.step t (f s) m g (o.map f)
  ended : ∀ g, V.ended g = U.ended g

/-- The identity ISA arrow. -/
def UIsa.Hom.id {γ : Type} (U : UIsa γ) : UIsa.Hom U U where
  f := fun s => s
  step {_ _ _ _ o} h := by cases o <;> exact h
  ended _ := rfl

/-- Composition of ISA arrows (diagrammatic order: first `u`, then `v`). -/
def UIsa.Hom.comp {γ : Type} {U V W : UIsa γ} (u : UIsa.Hom U V) (v : UIsa.Hom V W) :
    UIsa.Hom U W where
  f := v.f ∘ u.f
  step {_ _ _ _ o} h := by cases o <;> exact v.step (u.step h)
  ended g := (v.ended g).trans (u.ended g)

/-! ## Memory-system arrows -/

/-- A side condition on plain commits: thread, access list, view before, view after. -/
abbrev PlainCond := Nat → Option (List Event) → Memory → Memory → Prop

/-- No side condition. -/
def OkAll : PlainCond := fun _ _ _ _ => True

/-- The plain steps of `U` satisfy `Ok`. -/
def UIsa.PlainOk {γ : Type} (Ok : PlainCond) (U : UIsa γ) : Prop :=
  ∀ t s m g s' es m', U.step t s m g (.step s' es m') → Ok t es m m'

/-- **A memory-system arrow `M ⟶ N`**, for plain commits satisfying `Ok`: a simulation `R`
keeping views and the shared memory, under which `N` can match each of `M`'s steps. -/
structure MemSys.Hom (Ok : PlainCond) (M N : MemSys) where
  R : M.S → N.S → Prop
  view : ∀ {s n}, R s n → ∀ t, N.view n t = M.view s t
  mem : ∀ {s n}, R s n → N.mem n = M.mem s
  synced : ∀ {s n t}, R s n → M.synced s t → N.synced n t
  put : ∀ {s n}, R s n → ∀ m, R (M.put s m) (N.put n m)
  user : ∀ {s n t es m s'}, R s n → Ok t es (M.view s t) m → M.user t es s m s' →
    ∃ n₁ n', N.user t es n m n₁ ∧ Relation.ReflTransGen N.silent n₁ n' ∧ R s' n'
  silent : ∀ {s n s'}, R s n → M.silent s s' →
    ∃ n', Relation.ReflTransGen N.silent n n' ∧ R s' n'

/-- The identity memory-system arrow (for any side condition). -/
def MemSys.Hom.id (Ok : PlainCond) (M : MemSys) : MemSys.Hom Ok M M where
  R := Eq
  view h _ := h ▸ rfl
  mem h := h ▸ rfl
  synced h hy := h ▸ hy
  put h _ := h ▸ rfl
  user {_ _ _ _ _ s'} h _ hu := ⟨s', s', h ▸ hu, .refl, rfl⟩
  silent {_ _ s'} h hs := ⟨s', .single (h ▸ hs), rfl⟩

/-- Weaken the side condition of an arrow. -/
def MemSys.Hom.mono {Ok Ok' : PlainCond} {M N : MemSys} (h : MemSys.Hom Ok M N)
    (hle : ∀ t es m m', Ok' t es m m' → Ok t es m m') : MemSys.Hom Ok' M N :=
  { h with user := fun hr hok hu => h.user hr (hle _ _ _ _ hok) hu }

/-! ## Induced relation on process configurations -/

section
variable {γ : Type} {U V : UIsa γ} {Ok : PlainCond} {M N : MemSys}

/-- **The configuration relation induced by an ISA arrow and a memory-system arrow.** -/
def CfgRel (u : UIsa.Hom U V) (h : MemSys.Hom Ok M N)
    (C : MtCfg U.St γ M.S) (D : MtCfg V.St γ N.S) : Prop :=
  D.th = mapTh u.f C.th ∧ h.R C.ms D.ms ∧ D.ps = C.ps ∧ D.g = C.g ∧ D.mt = C.mt ∧
    D.status = C.status

/-- What a process shows: its exit status and its shared state (memory, primitive state, library
ghost, mode bit). -/
def MtCfg.obs (M : MemSys) {σ : Type} (C : MtCfg σ γ M.S) : Option Nat × Sh γ :=
  (C.status, C.sh M)

end

/-! ## Reflection: the extra hypotheses -/

/-- **Reflection hypotheses** for a relation `Rel` from `A`-states to `B`-states: every `B` step
from a related pair is matched by `A` steps, and every `B` fault comes from an `A` fault. These
are *not* consequences of a forward arrow; under them, safety of `A` gives safety of `B`. -/
structure Reflects {α β : Type} (SA : α → α → Prop) (FA : α → Prop) (SB : β → β → Prop)
    (FB : β → Prop) (Rel : α → β → Prop) : Prop where
  step : ∀ {a b b'}, Rel a b → SB b b' → ∃ a', Relation.ReflTransGen SA a a' ∧ Rel a' b'
  fault : ∀ {a b}, Rel a b → FB b → FA a

/-! ## SC into TSO -/

/-- The side condition under which TSO simulates SC: the plain step keeps the mapping list, and
(for a known access list that is neither locked nor fencing) replaying its write set onto the
memory before the step gives the memory after it. -/
def ScOk : PlainCond := fun _ es m m' =>
  m'.regions = m.regions ∧ ∀ es', es = some es' → barrier es' = false → overlay m (writesOf es' m') = m'

/-- The TSO state simulating an SC memory: that memory, every store buffer empty. -/
def ScTsoR (m : Memory) (s : TsoS) : Prop := s.mem = m ∧ ∀ t, s.buf t = []

end Silmaril.Process.Mt
