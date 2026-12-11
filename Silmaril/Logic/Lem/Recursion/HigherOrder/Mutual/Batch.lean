module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Symbols

/-! # Fresh simultaneous tables independent of a source declaration rule -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core
open Elaboration (World)

variable {n k : Nat} {S : Signature n k}

/-- Solutions for both designated interpretations of the predecessor.
Authorization to publish them is a separate source obligation. -/
structure Implementation (w : World) (u : Bodies w.frag S) where
  runtime : letI := w.types; ∀ δ, Solution u w.runtime δ
  generic : [TypeModel] → ∀ δ, Solution u w.model δ

/-- The round trip excludes collisions even between names of identical type. -/
structure Slots (w : World) (k : Nat) where
  key : Fin k → Elaboration.Key
  slot : ∀ i, (List.finRange k).find? (fun j => key j == key i) = some i
  fresh : ∀ i, w.lookup (key i) = none ∧ w.familyAt (key i) = none

namespace Slots
variable {w : World} (s : Slots w k) (S : Signature n k)

def names (x : Elaboration.Key) : Option (Elaboration.Entry S.fragment) :=
  ((List.finRange k).find? (fun j => s.key j == x)).map fun i => ⟨S.scheme i, .fn i⟩

theorem key_of_names {x c} (h : s.names S x = some c) : x = s.key (S.slot c.2) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have eq := List.find?_some hi
  exact (eq_of_beq eq).symm

variable (runtime : @Model w.types S.fragment) (generic : [TypeModel] → Model S.fragment)

/-- Bookkeeping at the exported schemes. A client changing parameter
order must justify its transported models and declaration separately. -/
def batch : Elaboration.Primitives w :=
  { frag := S.fragment, symbolEq := S.symbolEq, names := s.names S
    fresh := fun _ c h => (s.key_of_names S h).symm ▸ (s.fresh (S.slot c.2)).1
    unique := fun _ _ _ h h' => (s.key_of_names S h).trans (s.key_of_names S h').symm
    reference := runtime, implementation := runtime, correct := rfl
    abstractModel := generic }

theorem batch_lookup (i : Fin k) :
    (w.install (s.batch S runtime generic)).lookup (s.key i) = some ⟨S.scheme i, .inr (.fn i)⟩ := by
  simp only [Elaboration.World.install, Elaboration.World.batch, batch, names, s.slot, Option.map_some]
  rfl

variable {S} {u : Bodies w.frag S} (q : Implementation w u)

def primitives : Elaboration.Primitives w :=
  letI := w.types
  s.batch S (Solution.model q.runtime) (fun [_] => Solution.model q.generic)

theorem lookup (i : Fin k) :
    (w.install (s.primitives q)).lookup (s.key i) = some ⟨S.scheme i, .inr (.fn i)⟩ :=
  s.batch_lookup S _ _ i

theorem installed : letI := w.types; ClosedTargets (sides u) (w.install (s.primitives q)).runtime :=
  letI := w.types
  (targets_iff _ _).mpr fun δ => (q.runtime δ).solves

theorem installed_generic {D : TypeModel} :
    ClosedTargets (sides u) (@World.model (w.install (s.primitives q)) D) :=
  (targets_iff _ _).mpr fun δ => (q.generic δ).solves

end Slots
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
