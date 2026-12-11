module

public import Silmaril.Logic.Lem.Reconstruction.Language.Meaning
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Composition

/-! # Cutting a source model at an original declaration or file boundary -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {D : TypeModel} {t : Surface.Target} {a : Selection} {g m u : Store} (I : Basis D)
    {A : Valuation D g} {B : Valuation D u} {ls : Statements}

/-- Interpreting a declaration and the rest of its block requires a
common intermediate valuation. This also covers a whole child module. -/
theorem Trace.models_append {xs ys} (x : Language.Trace t g xs m) (y : Language.Trace t m ys u) :
    (x.append y).Models I A B ls ↔
      ∃ C l r, x.Models I A C l ∧ y.Models I C B r ∧ ls = l ++ r :=
  Proofs.trace_append I x y

/-- No realization or totality hypothesis is needed for decomposition. -/
theorem Development.models_append {reg mid out}
    (x : Language.Development a reg g mid m) (y : Language.Development a mid m out u) :
    (x.append y).Models I A B ls ↔
      ∃ C l r, x.Models I A C l ∧ y.Models I C B r ∧ ls = l ++ r :=
  Proofs.chain_append I x.files y.files

end Silmaril.Logic.Lem.Reconstruction.Language
