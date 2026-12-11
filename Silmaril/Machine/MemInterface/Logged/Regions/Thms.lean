module

public import Silmaril.Machine.MemInterface.Logged.Regions.Defs
public import Silmaril.Machine.MemInterface.Logged.Thms
public import Silmaril.Machine.Block.Paths.Thms
import Silmaril.Proofs.Machine.MemInterface.Logged.Regions.Expansion
import Silmaril.Proofs.Machine.MemInterface.Logged.Regions.Projection

/-! # First-exit programs at request scheduling cuts -/

public section

namespace Silmaril.Machine.MemInterface.Logged.Regions

open V2.Free Block

variable {I : Interface} {Y S A L Op T B R Tid M : Type}
  {P : Program I S A L Op T} {src : B → Paths.Source L Op}
  {g : Paths.Region S L B} {s : S} {a b : S → Paths.Terminal T} {width : Nat}

/-- Compose at normal exits. Only continuations at reachable leaves need to agree. -/
theorem resume_congr (p : Tree I S T) {f h : S → Tree I S T}
    (eq : ∀ es t, Branch p es (.ok t) → f t = h t) : resume p f = resume p h :=
  Proofs.resume_congr p eq

/-- Equality of whole reply-dependent computations, for *independent* cutoff policies. -/
theorem Program.routed_eq [DecidablePred g.support] {n m : Nat} (wire : P.isa.Wired src g)
    (bound : P.Bounded src g width) (admit : g.admit s)
    (rank : g.rank (P.isa.here s) < n) (size : n * width ≤ m) :
    P.routed src g a n s = P.dispatch g b m s :=
  Proofs.routed_eq wire bound admit rank size

/-- A completed branch is a first exit (including tagged terminals) of the block relation. -/
theorem Program.first_exit [DecidablePred g.support] {n es y}
    (wire : P.isa.Wired src g) (admit : g.admit s) (rank : g.rank (P.isa.here s) < n)
    (run : Branch (P.routed src g a n s) es y) :
    Paths.first P.isa.here g.support (P.isa.routed src g) s es y :=
  Proofs.first_exit wire admit rank run

/-- Link another region (or any suffix) at the first normal exit. No agreement
is needed on states outside the normal exit relation or on terminal outcomes. -/
theorem Program.link_eq [DecidablePred g.support] {n m : Nat} (wire : P.isa.Wired src g)
    (bound : P.Bounded src g width) (admit : g.admit s)
    (rank : g.rank (P.isa.here s) < n) (size : n * width ≤ m)
    {f h : S → Tree I S T}
    (agree : ∀ es t, Paths.first P.isa.here g.support (P.isa.routed src g) s es (.ok t) →
      f t = h t) :
    resume (P.routed src g a n s) f = resume (P.dispatch g b m s) h := by
  rw [← Program.routed_eq (a := a) wire bound admit rank size]
  exact resume_congr _ (fun es t run => agree es t (Program.first_exit wire admit rank run))

variable {e : Entries S L B R Tid} [∀ t, DecidablePred (e.region t).support]

theorem Entries.threads_eq (cert : e.Certified P src width) :
    e.routed P src a = e.dispatch P b width := by
  funext t
  obtain ⟨entry, wire, bound⟩ := cert t
  exact Program.routed_eq wire bound entry (Nat.lt_succ_self _) (Nat.le_refl _)

/-- Use the *same* step relation on both sides, e.g. Step H or WithSilent H XFlush.
The endpoint can be any intermediate cut, with all continuations and shared state fixed. -/
theorem Entries.runs_iff (cert : e.Certified P src width)
    (step : ((Tid → Tree I S T) × M) → List (Tid × Exchange I) →
      ((Tid → Tree I S T) × M) → Prop) {m es cut} :
    Trace.Runs step (e.routed P src a, m) es cut ↔
      Trace.Runs step (e.dispatch P b width, m) es cut := by
  rw [Entries.threads_eq (b := b) cert]

/-- Equality of the possible finite effect sets at each fixed cut. -/
theorem Entries.effects_iff (cert : e.Certified P src width)
    (step : ((Tid → Tree I S T) × M) → List (Tid × Exchange I) →
      ((Tid → Tree I S T) × M) → Prop) {m cut} {X : Type}
    (observe : Tid × Exchange I → Option X) (seen : Set X) :
    (∃ es, Trace.Runs step (e.routed P src a, m) es cut ∧ effects observe es = seen) ↔
    (∃ es, Trace.Runs step (e.dispatch P b width, m) es cut ∧ effects observe es = seen) := by
  rw [Entries.threads_eq (b := b) cert]

variable [DecidableEq Tid] {H : Interleaving.Handler I Tid M} {silent : M → M → Prop}

theorem withSilent {x y : (Tid → FreeI I Y) × M} {es}
    (path : Trace.Runs (Interleaving.Step H) x es y) :
    Trace.Runs (WithSilent H silent) x es y := by
  induction path with
  | refl => exact .refl _
  | cons edge _ ih => exact .cons (.request edge) ih

theorem local_branch {x y : (Tid → FreeI I Y) × M} {es} {t : Tid} {z : Y}
    (path : Trace.Runs (WithSilent H silent) x es y) (done : y.1 t = .ret z) :
    Branch (x.1 t) (localLog t es) z :=
  Proofs.local_branch path done

/-- Other threads can still be pending. The local relation forgets handler constraints. -/
theorem Entries.completed (cert : e.Certified P src width) {m es cut t z}
    (path : Trace.Runs (WithSilent H silent) (e.routed P src a, m) es cut)
    (done : cut.1 t = .ret z) :
    P.isa.regions src e.regions (e.id t) (e.start t) (localLog t es) z := by
  obtain ⟨entry, wire, _⟩ := cert t
  exact ⟨entry, Program.first_exit (g := e.region t) wire entry (Nat.lt_succ_self _)
    (local_branch path done)⟩

theorem Entries.completed_step (cert : e.Certified P src width) {m es cut t z}
    (path : Trace.Runs (Interleaving.Step H) (e.routed P src a, m) es cut)
    (done : cut.1 t = .ret z) :
    P.isa.regions src e.regions (e.id t) (e.start t) (localLog t es) z :=
  Entries.completed cert (withSilent (silent := fun _ _ => False) path) done

end Silmaril.Machine.MemInterface.Logged.Regions
