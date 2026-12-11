module

public import Silmaril.Logic.Lem.Development.Coverage.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Models

/-! # Assignments to newly published numeric family keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Core (Hom)
open Elaboration (Key Primitives Publication)
open Development (InstallPolicy)

/-- Require only this family inclusion in each primitive batch that
advertises the canonical key. Unrelated symbols are unrestricted. -/
def ReferenceFamilyAt (P : InstallPolicy) (k : Key) : Prop :=
  ∀ {w} (p : Primitives w) (g : Family p.frag), p.families.lookup k = some g →
    ∀ N ∈ (P p).admitted,
      N.reduct (g.hom.comp Hom.right) = (Core.Interpretation.mk w.types p.reference).reduct g.hom

/-- The original spelling, alias and conjunction of constraints have
a meaning even before any carrier or term is supplied. -/
def Promise (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ x ascii ty sig, d.val = .spec x ascii ty ∧ p.pendingFamily = some (x.val, ascii, sig) ∧ WrittenDomain ty sig

end Silmaril.Logic.Lem.Numeric.Source.Whole
