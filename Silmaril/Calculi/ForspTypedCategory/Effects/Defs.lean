module

public import Silmaril.Calculi.ForspTypedCategory.Interaction.Thms
public import Silmaril.Calculi.ForspElgot.Kleisli.Thms

/-! # Kleisli interpretations of erased typed programs -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory Forsp.Reference Elgot

universe u

abbrev Machine := Forsp.Carriers.lists String Int64 Prim World
abbrev Outcome := ForspTyped.Partial.Outcome String Int64 Prim World
abbrev Event := ForspITree.Event String Int64 Prim World
abbrev Requests := ITree.Tree Event

abbrev Handler (m : Type → Type u) := Prim → State → m Machine.Reply

/-- Regard functions as pure computations. -/
def returns (m : Type → Type u) [Monad m] [LawfulMonad m] : Type ⥤ KleisliCat m where
  obj := KleisliCat.mk m
  map f x := pure (f x)
  map_id _ := rfl
  map_comp f g := funext fun x => (pure_bind (f x) (fun y => pure (g y))).symm

/-- Resolve each request by the reference handler, retaining all changes
to the store, including allocation. -/
def referenceHandler (m : Type → Type u) [Monad m] : Handler m :=
  fun p st => pure (handler p st)

variable {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Interpret typed code in the full untyped outcome space. Success
threads its store into the next arrow and faults skip it. -/
def effects (h : Handler m) : Interface ⥤ KleisliCat m :=
  erasure ⋙ (ForspElgot.Interpretation.mk (A := Machine) rules h).semantics

/-- Leave requests uninterpreted in weak interaction trees. -/
noncomputable def trees : Interface ⥤ KleisliCat Requests := effects ForspElgot.request

end Silmaril.Calculi.ForspTypedCategory
