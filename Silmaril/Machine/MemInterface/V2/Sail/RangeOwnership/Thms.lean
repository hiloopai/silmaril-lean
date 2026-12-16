module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawRuns
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Languages
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Streams
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Typing

/-!
# Race freedom from Neel Krishnaswami's concurrent separation logic

New Silmaril proofs about the original pool relation and the raw mixed
Sail scheduler. See the topic guide and `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Rights Scheduled)

section Entry
open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.RAModelBridge
open Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

/-- Check the one erased tree at a program entry. -/
theorem static_init {X : Type} [Nominal Nat X] {c : SchedulerRA.Tree X} {K : Finset Nat}
    (hs : HasSupp (𝔸 := Nat) c) (acts : SSA.Machine.Acts persistentLocks c) :
    Static ⟨St.init c, K⟩ :=
  Proofs.static_init hs acts

variable {Γ : Ctx Std.sig} {l k : Std.sig.LTy} {L : LTyR (Std.thr Nat).parts Γ l}
  {γ : (Std.model Nat).env Γ} {h : Heap Nat} {s : ReleaseAcquire.Start Nat}

/-- Open standard CSL derivations supply the pool invariant, with arbitrary result labels. -/
theorem typed_region {P : CAssn (Std.thr Nat) Γ} {r : CTm (Std.thr Nat) Γ l .reg}
    {ε : (Std.eff Nat).E Γ}
    (der : CDer (Std.specs Nat) (Std.eff Nat) (Std.ax Nat) (.reg .part L r P ε))
    (pre : h ∈ ReleaseAcquire.entry (P.sat γ)) (adm : s.admits (supp γ) h) :
    Certified s.root (startAt s.root (r.den γ) s.memory) :=
  Proofs.typed_region der pre adm

/-- For a label application also reserve the names of the label argument. -/
theorem typed_label {M : LTyR (Std.thr Nat).parts Γ k} {t : CTm (Std.thr Nat) Γ l (.lab k)}
    {a : (Std.model Nat).lab k}
    (der : CDer (Std.specs Nat) (Std.eff Nat) (Std.ax Nat) (.lab .part L t M))
    (pre : h ∈ ReleaseAcquire.entry (M.at γ a)) (adm : s.admits (supp γ ∪ supp a) h) :
    Certified s.root (startAt s.root (t.den γ a) s.memory) :=
  Proofs.typed_label der pre adm

end Entry

open InfiniteScheduler (RawState Tick raw ControlPath Follows RawRuns)
open MixedScheduler (site)
open _root_.SSA.RAModelBridge (Certified)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {x y : RawState X} {z : Tick}
  {o r : Rights} {m : Mem} {es : List (Action Nat)}

/-- One initial assignment works for every finite or infinite schedule from this source cut. -/
theorem of_certified {c : MixedScheduler.Source X} (cert : Certified root c)
    (eq : SchedulerRA.agrees m c.mem.heap) : ∃ o, At root (site c) m o :=
  Proofs.of_certified cert eq

/-- A standard pool witness suffices on its own, with no histories or visibility premise. -/
theorem of_source {q : Site X} {w : SSA.Heap Nat} {g : Piece} {D : Finset Nat}
    {s : SSA.RAModelBridge.Parts Nat X} (inv : SourceAt root q w g D s) (eq : SchedulerRA.agrees m w) :
    ∃ o, Accounts s g o ∧ At root q m o := by
  obtain ⟨_, fit⟩ := inv.rel.whole
  obtain ⟨o, h⟩ := Proofs.accounts_exists fit
  exact ⟨o, h, w, g, D, s, eq, inv, h⟩

/-- Every visible turn can be annotated. Only an SC-feasible reply must preserve the invariant. -/
theorem annotate_offer {t : Nat} {a : Action Nat} (start : At root x.1 m o)
    (st : (Protocol.schedule (raw root)).Tr x (.effect t a) y) :
    ∃ r, (Protocol.schedule (MixedScheduler.program root)).Tr (label x o) (.effect t a) (label y r) ∧
      ∀ v, Protocol.step m a v → At root y.1 v r :=
  Proofs.annotate_offer start st

/-- Erase any permission turn without changing the request, reply or protocol world. -/
theorem forget (st : (Protocol.schedule (MixedScheduler.program root)).Tr (label x o) z (label y r)) :
    (Protocol.schedule (raw root)).Tr x z y :=
  Proofs.forget st

variable {b : RaceLadder.Model} {s : Store b} {a : Action Nat}

/-- Lift an actual raw word, including the current owner’s overlay at an undrained TSO cut. -/
theorem annotate_prefix (fixed : Static x.1) (inv : At root x.1 m o)
    (sched : Visible.Runs (Protocol.schedule (raw root)) x es y)
    (mem : Execution (step b) (origin b m) es s) :
    ∃ r, Static y.1 ∧ At root y.1 (observe b r s) r ∧
      Scheduled root (label x o) es (label y r) ∧ Execution Protocol.step m es (observe b r s) :=
  Proofs.annotate_prefix fixed inv sched mem

/-- Order even the final offered access, without a successful memory step for it. -/
theorem offered_permissions (fixed : Static x.1) (inv : At root x.1 m o)
    (sched : Visible.Runs (Protocol.schedule (raw root)) x (es ++ [a]) y)
    (mem : Execution (step b) (origin b m) es s) :
    ∃ r, Execution MixedScheduler.Transfer o (es ++ [a]) r :=
  Proofs.offered_permissions fixed inv sched mem

/-- Neither policy reaches a first race on the original, uninstrumented graph. -/
theorem no_fault (fixed : Static x.1) (inv : At root x.1 m o) (p : Policy) (b : RaceLadder.Model) :
    ¬ Fault (Protocol.schedule (raw root)) id p (step b) x (origin b m) :=
  Proofs.no_fault fixed inv p b

/-- Program-wide race freedom from a source certificate, in any initial protocol world. -/
theorem program_drf {c : MixedScheduler.Source X} (cert : Certified root c)
    (eq : SchedulerRA.agrees m c.mem.heap) (fixed : Static (site c)) (w : Protocol.World Nat)
    (p : Policy) (b : RaceLadder.Model) :
    ¬ Fault (Protocol.schedule (raw root)) id p (step b) (site c, w) (origin b m) := by
  obtain ⟨o, inv⟩ := of_certified cert eq
  exact no_fault (x := (site c, w)) fixed inv p b

/-- Keep the word, the raw endpoints and the final bytes. -/
theorem ra_iff_sc {v : Mem} (fixed : Static x.1) (inv : At root x.1 m o) :
    Protocol.RARuns (raw root) x y m es v ↔
      Visible.Runs (Protocol.schedule (raw root)) x es y ∧ Execution Protocol.step m es v :=
  Protocol.ra_iff_sc_of_no_fault (no_fault fixed inv .conflict .sc)

/-- Empty final buffers are required when the observation is shared memory. -/
theorem tso_iff_sc {v : Mem} (fixed : Static x.1) (inv : At root x.1 m o)
    (sched : Visible.Runs (Protocol.schedule (raw root)) x es y) :
    Execution MixedScheduler.buffered (xembed m) es (xembed v) ↔ Execution Protocol.step m es v := by
  refine ⟨fun h => ?_, MixedScheduler.tso_embed⟩
  obtain ⟨_, _, _, ctl, _⟩ := annotate_prefix (b := .tso) fixed inv sched h
  exact MixedScheduler.tso_replay ctl h

variable {q : Nat → RawState X} {k : Nat → Tick} {v : Nat → Store b}

/-- Follow the very same machine stream and choose one consistent sequence of owners. -/
theorem annotate_stream (fixed : Static (q 0).1) (start : At root (q 0).1 m o)
    (ctrl : ∀ n, (Protocol.schedule (raw root)).Tr (q n) (k n) (q (n + 1)))
    (init : v 0 = origin b m) (exec : Follows (step b) k v) :
    ∃ f : Nat → Rights, f 0 = o ∧ (∀ n, At root (q n).1 (observe b (f n) (v n)) (f n)) ∧
      InfiniteScheduler.Runs .sc root (fun n => label (q n) (f n)) k
        (fun n => observe b (f n) (v n)) :=
  Proofs.annotate_stream fixed start ctrl init exec

/-- An infinite execution exists exactly when there is a coherent owned SC execution on these ticks. -/
theorem raw_iff (fixed : Static (q 0).1) (start : At root (q 0).1 m o) :
    RawRuns b root q k m ↔ ∃ (f : Nat → Rights) (u : Nat → Mem), f 0 = o ∧ u 0 = m ∧
      (∀ n, At root (q n).1 (u n) (f n)) ∧
      InfiniteScheduler.Runs .sc root (fun n => label (q n) (f n)) k u :=
  Proofs.raw_iff fixed start

/-- Infinite executions of the three raw bases coincide at fixed control and replies. -/
theorem raw_iff_sc (fixed : Static (q 0).1) (start : At root (q 0).1 m o) :
    RawRuns b root q k m ↔ RawRuns .sc root q k m :=
  (raw_iff fixed start).trans (raw_iff fixed start).symm

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership
