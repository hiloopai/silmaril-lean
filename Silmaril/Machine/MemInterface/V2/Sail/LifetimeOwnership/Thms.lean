module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Buffered
public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Graph
public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Trace
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Graph
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Source

/-! # Lifetime words at Neel Krishnaswami's pinned SSA scheduler -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership

open _root_.SSA Nom SepAlg RAModelBridge
open scoped Pointwise
open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (site Source)
open SchedulerRA (agrees)
variable {X : Type} [Nominal Nat X] {root : Nat} {q z : Cut X} {c d : Source X}
  {es : List Event} {B : Finset Nat} {m n : Mem} {h k : Alloc.Heap}

/-- Every initial standard heap has zero clocks, including in the frame. -/
theorem fresh_start (tree : (Std.thr Nat).Tr X) (w : Heap Nat) :
    FreshClock (start root tree w) := fun _ _ => rfl

/-- This bound is inductive even across source turns outside the word fragment. -/
theorem clock_step (cert : Certified root c) (hf : FreshClock c) (go : Step root c B d) : FreshClock d :=
  Proofs.clock_step cert hf go

/-- Forget the labels to obtain a bridge run and the actual allocator calls. -/
theorem erase (go : Path root c h es B d k) :
    Run root c B d ∧ agrees k.bytes d.mem.heap ∧ Execution Calls h es k :=
  Proofs.erase go

/-- No binder reuses a name, even if a previous cell was freed or a child joined. -/
theorem fresh_binders (go : Execution (Offer root) q es z) :
    (es.filterMap Event.binder).Nodup ∧ Disjoint (es.filterMap Event.binder).toFinset q.site.known ∧
      z.site.known = q.site.known ∪ (es.filterMap Event.binder).toFinset :=
  Proofs.fresh_binders go

/-- The pinned scheduler binds precisely these names, even ones no longer live. -/
theorem path_binders (go : Path root c h es B d k) : B = (es.filterMap Event.binder).toFinset :=
  Proofs.path_binders go

/-- Produce a labelled path with agreement at every cut and a certified residual. -/
theorem source (offers : Execution (Offer root) q es z)
    (sc : Execution Protocol.step m (es.map Event.action) n)
    (cert : Certified root c) (hf : FreshClock c)
    (ctrl : site c = q.site) (eq : agrees (q.ledger.heap m).bytes c.mem.heap) :
    ∃ B d, Path root c (q.ledger.heap m) es B d (z.ledger.heap n) ∧ site d = z.site ∧
      Certified root d ∧ FreshClock d :=
  Proofs.source offers sc cert hf ctrl eq

/-- Replay any one synchronized Sail history without a DRF or source-simulation premise. -/
theorem ra_source {s : Protocol.RAState Nat} (offers : Execution (Offer root) q es z)
    (ra : Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m)) (es.map Event.action) s)
    (cert : Certified root c) (hf : FreshClock c)
    (ctrl : site c = q.site) (eq : agrees (q.ledger.heap m).bytes c.mem.heap) :
    ∃ B d, Path root c (q.ledger.heap m) es B d (z.ledger.heap (RA.finalMem s.bytes)) ∧ site d = z.site ∧
      Certified root d ∧ FreshClock d := by
  obtain ⟨_, inv⟩ := RangeOwnership.of_certified cert eq
  exact source offers (ra_prefix (ctrl ▸ inv) offers ra).1 cert hf ctrl eq

/-- An exit is an actual scheduler exit with the same binder, result and heap. -/
theorem exits {x : X} (cert : Certified root c) (go : Path root c h es B d k) (done : d.pool.Done x) :
    Exits root c B x d ∧ (Std.model Nat).Mt.withSched.Exits (SSA.run c.pool) c.mem.heap B x d.mem.heap :=
  ⟨⟨(erase go).1, done⟩, exits_project cert ⟨(erase go).1, done⟩⟩

/-- Recover the original framed postcondition, with its nominal quantifiers. -/
theorem post {g : Heap Nat} {Q : Set (X × Heap Nat)} {x : X}
    (spec : Correct root c g Q) (go : Path root c h es B d k) (done : d.pool.Done x) :
    ∃ B₁ x₁ h' w₁, Res.mk B (x, d.mem.heap) = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧
      Avoids B₁ Q ∧ Join h' g w₁ ∧ (x₁, h') ∈ Q :=
  spec.post B x d (exits spec.certified go done).1

/-! ## The Sail first-race and whole-program observers -/

theorem visible_iff : Visible.Runs (schedule root) q es z ↔ Execution (Offer root) q es z :=
  Proofs.visible_iff

theorem raSteps_iff {s u : Protocol.RAState Nat} :
    Execution raStep s es u ↔ Execution Protocol.RAStep s (es.map Event.action) u :=
  Proofs.raSteps_iff

/-- All simulated prefixes and even the next tentative reply pass both race policies. -/
theorem no_fault {o : MixedScheduler.Rights} (inv : RangeOwnership.At root q.site (q.ledger.heap m).bytes o)
    (p : Policy) :
    ¬ RaceUB.Fault (schedule root) Event.action p Calls q (q.ledger.heap m) ∧
    ¬ RaceUB.Fault (schedule root) Event.action p raStep q (Protocol.RAState.embed (RA.initial m)) ∧
    ¬ RaceUB.Fault (schedule root) Event.action p Buffered q (xembed m) :=
  Proofs.no_fault inv p

/-- A standard CSL certificate provides the entire initial permission premise. -/
theorem program_drf (cert : Certified root c) (ctrl : site c = q.site)
    (eq : agrees (q.ledger.heap m).bytes c.mem.heap) (p : Policy) :
    ¬ RaceUB.Fault (schedule root) Event.action p Calls q (q.ledger.heap m) ∧
    ¬ RaceUB.Fault (schedule root) Event.action p raStep q (Protocol.RAState.embed (RA.initial m)) ∧
    ¬ RaceUB.Fault (schedule root) Event.action p Buffered q (xembed m) := by
  obtain ⟨_, inv⟩ := RangeOwnership.of_certified cert eq
  exact no_fault (ctrl ▸ inv) p

/-- Compare the existing Sail observations including their whole-program UB clause.
Decode retained RA histories using the ledger at the same final control cut. -/
theorem accepts_iff {o : MixedScheduler.Rights} (inv : RangeOwnership.At root q.site (q.ledger.heap m).bytes o)
    (p : Policy) (v : Mem) :
    Accepts (schedule root) Event.action p raStep (fun u => (z.ledger.heap (RA.finalMem u.bytes)).bytes)
        q z (Protocol.RAState.embed (RA.initial m)) es v ↔
      Accepts (schedule root) Event.action p Calls Alloc.Heap.bytes q z (q.ledger.heap m) es v :=
  Proofs.accepts_iff inv p v

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership
