module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Defs
import Silmaril.Proofs.Logic.Lem.Standard.Variant.Indexed

/-! # Published indexed constructors at every type and width -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Variant.Indexed

open Datatype Core Elaboration
open Adapter (anchor)
variable {P : Adapter.Prepared} {w : World} {g : Datatype.Indexed.Schema}

theorem ofDeclared {ds} (src : Adapter.Declared P w g.header.modulePath ds)
    (names : (Source.inductives ds).map (·.name.val) = g.header.names)
    (same : Unique P g) : Exported w g :=
  Proofs.ofDeclared src names same

/-- Check a proposed schema without evaluating constructor applications.
A lexical occurrence supplies existence. -/
def exports? {t ss} (d : Standard.Linked t ss) (g : Datatype.Indexed.Schema) :
    Option (PLift (Exported d.development.world g)) := do
  let ds ← declaration? d g.header.modulePath g.header.names
  if same : Unique d.prepared.groups g then return ⟨ofDeclared ds.property.1 ds.property.2 same⟩ else none

variable (E : Exported w g) {i : g.header.Index} {c : g.group.Tag i} {x : String}
  (name : (g.group.body i).constructorName c = some x)

include name in
theorem Exported.atSymbol (ordinary : (g.heads i).numArity = 0)
    {z : w.frag.Const ⟨_, g.labels.ctorTy i c anchor⟩}
    (found : w.lookup (g.header.modulePath ++ [x]) = some ⟨_, z⟩) :
    letI := w.types
    w.runtime _ z = E.layout.model _ (.ctor i c anchor) := by
  let _ := w.types; obtain ⟨z', k, eq⟩ := (E.exports i c x name).ordinary ordinary
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (k.symm.trans found))).2
  exact funext eq

include name in
/-- The erased scheme may be propositionally equal to the ordered
arrow type. Heterogeneous equality preserves the numeric instance. -/
theorem Exported.atFamily (sized : (g.heads i).numArity ≠ 0) :
    letI := w.types
    ∃ f : Pattern.Includes w.runtime E.layout.model,
      w.familyAt (g.header.modulePath ++ [x]) = some ((g.labels.ctorFamily i c).map f.hom) ∧
      ∀ ν ok δ, HEq (w.runtime _ (((g.labels.ctorFamily i c).map f.hom).symbol ν ok) δ)
        (E.layout.model _ (.ctor i c ν) δ) :=
  (E.exports i c x name).family sized

end Silmaril.Logic.Lem.Standard.Variant.Indexed
