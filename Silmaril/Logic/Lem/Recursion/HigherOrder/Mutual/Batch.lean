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

section
variable {G : Fragment} (entry : Fin k → Elaboration.Entry G)

def namesAt (x : Elaboration.Key) : Option (Elaboration.Entry G) :=
  ((List.finRange k).find? (fun j => s.key j == x)).map entry

variable (index : Elaboration.Entry G → Fin k) (hit : Function.LeftInverse index entry)

include hit in
theorem key_at {x c} (h : s.namesAt entry x = some c) : x = s.key (index c) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have found := List.find?_some hi
  simpa only [hit i] using (eq_of_beq found).symm

variable (eq : G.SymbolEq) (runtime : @Model w.types G) (generic : [TypeModel] → Model G)

/-- Name and freshness bookkeeping, independent of the public type arities. -/
def batchAt : Elaboration.Primitives w :=
  { frag := G, symbolEq := eq, names := s.namesAt entry
    fresh := fun _ c h => (s.key_at entry index hit h).symm ▸ (s.fresh (index c)).1
    unique := fun _ _ _ h h' => (s.key_at entry index hit h).trans (s.key_at entry index hit h').symm
    reference := runtime, implementation := runtime, correct := rfl
    abstractModel := generic }

theorem batchAt_lookup (i : Fin k) :
    (w.install (s.batchAt entry index hit eq runtime generic)).lookup (s.key i) =
      some ((entry i).map Hom.right) := by
  simp only [Elaboration.World.install, Elaboration.World.batch, batchAt, namesAt, s.slot, Option.map_some]

end

def names (x : Elaboration.Key) : Option (Elaboration.Entry S.fragment) :=
  s.namesAt (fun i => ⟨S.scheme i, .fn i⟩) x

theorem key_of_names {x c} (h : s.names S x = some c) : x = s.key (S.slot c.2) :=
  s.key_at _ (fun a => S.slot a.2) (fun _ => rfl) h

variable (runtime : @Model w.types S.fragment) (generic : [TypeModel] → Model S.fragment)

/-- Bookkeeping at the exported schemes. A client changing parameter
order must justify its transported models and declaration separately. -/
def batch : Elaboration.Primitives w :=
  s.batchAt (G := S.fragment) (fun i => ⟨S.scheme i, .fn i⟩) (fun a => S.slot a.2) (fun _ => rfl)
    S.symbolEq runtime generic

theorem batch_lookup (i : Fin k) :
    (w.install (s.batch S runtime generic)).lookup (s.key i) = some ⟨S.scheme i, .inr (.fn i)⟩ :=
  s.batchAt_lookup _ _ _ _ runtime generic i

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
