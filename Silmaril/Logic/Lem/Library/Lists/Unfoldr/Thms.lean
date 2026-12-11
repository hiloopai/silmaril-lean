module

public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
public import Silmaril.Logic.Lem.Recursion.Unfold.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! # Link the declaration and realize the checked guarded equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Unfoldr
open Core Elaboration Recursion
open scoped Shallow
set_option maxRecDepth 40000

variable (isa : Bool) {other : Outside} (v : Supply other)

abbrev plan := (Unfold.imports isa).1

theorem prepared : Standard.prepare (Unfold.target isa) Unfold.inputs.val = .ok (plan isa) := by
  cases isa <;> lem_rfl

def policy := (rules (Unfold.target isa)).union (plan isa).rules rfl

def hooks : Hooks (some (policy isa)) (Unfold.types isa) :=
  ((adapterWith v (Unfold.target isa) (plan isa).groups).combine (plan isa).adapter rfl).hooks

def project := Unfold.inputs.link (policy isa) (Unfold.types isa) (hooks isa v) (by cases isa <;> lem_rfl)

def value := (Shallow.value? (project isa v).development key scheme).get (by cases isa <;> lem_rfl)

theorem linked_ok : linkSourcesWith (policy isa) (Unfold.types isa) (hooks isa v) Unfold.sources =
    .ok (project isa v) :=
  Unfold.inputs.link_ok _

theorem value_eq : (value isa v).apply = v.val (Unfold.prior isa) (Unfold.types isa) := by
  cases isa <;> lem_rfl

attribute [local irreducible] project Unfold.imports Unfold.variant

/-- The output of the common file linker is the solution for the original
checked body, including the caller's choices at nonterminating seeds. -/
theorem solution :
    (value isa v).apply = fun δ => Unfold.solution isa δ (other (Unfold.types isa) δ) :=
  (value_eq isa v).trans (supply_eq (Unfold.variant isa).law v)

theorem targets :
    letI := Unfold.types isa
    ClosedTargets (Unfold.sides isa) (Unfold.onDomain isa (value isa v).apply) := by
  rw [solution]
  exact Unfold.realize isa _

theorem after {w : World} (e : Extension (project isa v).development.world w) :
    let M := w.runtimeAt (e.types_eq.trans (project isa v).development.files.extension.types_eq)
    M scheme (e.hom scheme (value isa v).symbol) =
      fun δ => Unfold.solution isa δ (other (Unfold.types isa) δ) := by
  have eq := e.runtimeAt_reduct (project isa v).development.files.extension.types_eq
  exact (congrFun (congrFun eq scheme) (value isa v).symbol).trans (solution isa v)

end Silmaril.Logic.Lem.Library.Lists.Unfoldr
