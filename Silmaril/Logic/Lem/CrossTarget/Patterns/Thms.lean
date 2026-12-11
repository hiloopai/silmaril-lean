module

public import Silmaril.Logic.Lem.CrossTarget.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Patterns

/-! # Original installations for all names of a pattern binding -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Spine
open Elaboration
variable {ss : Sources} {h : Spine .hol ss} {i : Spine .isabelle ss}

/-- A non-simple lhs or a constructor in either frozen namespace.
Even a binding with no names requires two checked installations. -/
theorem SelectionChecks.destructured {manual k l ts b} (ok : Spine.SelectionChecks h i manual)
    (src : (k, ⟨l, .value (.plain ts b)⟩) ∈ declarations h.source.inputs)
    (pat : bindingRhs b = none ∨ h.patterns.namesAt l ≠ none ∨ i.patterns.namesAt l ≠ none) :
    ∃ xs, h.Destructured k ⟨l, .value (.plain ts b)⟩ xs ∧ i.Destructured k ⟨l, .value (.plain ts b)⟩ xs ∧
      ∀ x ∈ xs, Site.mk (k ++ [x]) l .ordinary ts ∈ h.rows i ∧ BinderTypes h.world i.world (k ++ [x]) :=
  Proofs.destructured ok src pat

theorem Named.row {path ts b x rhs} (src : h.Named i path (.value (.plain ts b)))
    (name : bindingRhs b = some (x, rhs)) :
    ∃ l, Site.mk (path ++ [x.val]) l .ordinary ts ∈ h.jointInventory i :=
  Proofs.namedRow src name

end Silmaril.Logic.Lem.CrossTarget.Spine
