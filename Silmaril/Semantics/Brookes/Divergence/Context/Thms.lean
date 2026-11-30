module

public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.Proofs.Semantics.Brookes.Divergence.Context.Counterexample

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v x

variable {Store : Type u} {A B : Type v} {X X' Y Y' Z : Type x}
variable {p : Machine Store X A} {q : Machine Store X' A} {r : Machine Store Z A}
variable {p' : Machine Store Y B} {q' : Machine Store Y' B}
variable {a : X} {b : X'} {c : Z} {a' : Y} {b' : Y'}

namespace Machine.ParallelRefines

/-- The empty context recovers the landed comparison in isolation. -/
theorem observationsLE (h : p.ParallelRefines a q b) : p.ObservationsLE a q b := h .hole

theorem refl (p : Machine Store X A) (a : X) : p.ParallelRefines a p a :=
  fun _ => ⟨fun {_ _} h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem trans (h : p.ParallelRefines a q b) (k : q.ParallelRefines b r c) :
    p.ParallelRefines a r c := fun ctx =>
  ⟨fun {_ _} mem => (k ctx).1 ((h ctx).1 mem),
    fun s obs mem => (k ctx).2.1 s obs ((h ctx).2.1 s obs mem),
    fun s trace mem => (k ctx).2.2 s trace ((h ctx).2.2 s trace mem)⟩

/-- Replacing the left branch preserves contextual refinement. -/
theorem par_left (h : p.ParallelRefines a q b) (peer : Machine Store Y B) (entry : Y) :
    (p.parallel peer).ParallelRefines (a, entry) (q.parallel peer) (b, entry) :=
  fun ctx => h (.parLeft peer entry ctx)

/-- Replacing the right branch preserves contextual refinement. -/
theorem par_right (h : p.ParallelRefines a q b) (peer : Machine Store Y B) (entry : Y) :
    (peer.parallel p).ParallelRefines (entry, a) (peer.parallel q) (entry, b) :=
  fun ctx => h (.parRight peer entry ctx)

/-- Both branches can be refined while preserving their ordered results. -/
theorem parallel (h : p.ParallelRefines a q b) (k : p'.ParallelRefines a' q' b') :
    (p.parallel p').ParallelRefines (a, a') (q.parallel q') (b, b') :=
  trans (par_left h p' a') (par_right k q b)

end Machine.ParallelRefines

/-- Equality of observations in all parallel contexts is closed under parallel. -/
theorem Machine.ParallelEquivalent.parallel
    (h : p.ParallelEquivalent a q b) (k : p'.ParallelEquivalent a' q' b') :
    (p.parallel p').ParallelEquivalent (a, a') (q.parallel q') (b, b') :=
  ⟨ParallelRefines.parallel h.1 k.1, ParallelRefines.parallel h.2 k.2⟩

/-- Isolated may refinement in both directions can miss an interference that
enables silent divergence. Starting from `false`, the peer takes precisely
the middle transition of the three-edge witness and then returns. -/
theorem Machine.isolated_observations_counterexample :
    let peer : Machine Bool (Option Unit) Unit :=
      Machine.once (Round.atomic fun s t _ => s = true ∧ t = false)
    ∃ (p : Machine Bool (Option Bool) Unit) (q : Machine Bool Unit Unit),
      p.ObservationsLE none q () ∧ q.ObservationsLE () p none ∧
      (∀ s, p.NoBehavior none s ∧ q.NoBehavior () s) ∧
      (∀ initial, (p.parallel peer).SilentDivergence (none, none) initial
        [(false, true), (true, false), (false, false)] ↔ initial = false) ∧
      (∀ s, ¬Nonempty ((q.parallel peer).InfiniteRun ((), none) s)) ∧
      ¬p.ParallelRefines none q () :=
  Proofs.Semantics.Brookes.Divergence.Context.isolated_observations_counterexample

end Silmaril.Semantics.Brookes.Divergence
