module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Thms

/-! # Parameters of the full mathematical collection interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Primitives
open Core

/-- The same eight imports are needed on both targets. On HOL4 the
ordered conversion is entirely abstract. On Isabelle only its behavior
on infinite sets requires a parameter. -/
def required : List Op :=
  [.fold, .size, .choose, .toList, .ordered, .entries, .findMin, .findMax]

abbrev Inputs (D : TypeModel) := (o : Op) → o ∈ required → o.Value D

/-- Do not take values for unimplemented comparisons or override the
source-defined Maybe codec. -/
def imports {D} (i : Inputs D) : Supply D := fun o => if h : o ∈ required then some (i o h) else none

variable {t : Surface.Target}

theorem required_iff (prover : t = .hol ∨ t = .isabelle) (o : Op) :
    o ∈ required ↔ o.external t ∧ ¬Unavailable.eligible t o ∧
      (o.needs t = .offDomain ∨ o.needs t = .foreign) := by
  rcases prover with rfl | rfl <;> cases o <;> decide +kernel

theorem coverage {D} (cs : Carriers D) (r : Option (Indreln.Source.Adapter.Results D)) (i : Inputs D)
    (prover : t = .hol ∨ t = .isabelle) (o : Op) :
    (cs.mathematical t r (imports i) o).isSome =
      (!Unavailable.eligible t o && (o != .lookup || r.isSome)) := by
  rw [cs.available]
  rcases prover with rfl | rfl <;> cases o <;> rfl

/-- The HOL4 source supplies its own delete and relId definitions. -/
theorem count (prover : t = .hol ∨ t = .isabelle) :
    (catalog.filter (fun o => o.external t && !Unavailable.eligible t o)).length =
      (if t == .hol then 31 else 33) := by
  rcases prover with rfl | rfl <;> decide +kernel

end Silmaril.Logic.Lem.Library.Collections.Client.Primitives
