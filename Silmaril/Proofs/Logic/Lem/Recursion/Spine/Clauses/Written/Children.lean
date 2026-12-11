module

public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Children
public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Scope

/-! # Only the pattern profile handles a function with cases -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Proofs
open Core Elaboration Reconstruction.Expression
open Recursion.Clauses.Written (Lexicon)
variable {ps : List String} {w : World} {s : Scope} {t : Surface.Target}

private theorem pattern {D : TypeModel} {O : @Pattern.Observations D} {F} {M : @Model D F}
    (R : Pattern.Resolver M ps.length) : ExposesRows (Pattern.Source.Form (ps := ps) R) := by
  intro q n qs tag
  cases tag with
  | input s h A => cases h <;> trivial
  | function s ts h A => cases h <;> first | trivial | exact ⟨rfl, fun _ _ => rfl⟩

theorem exposes (l : Lexicon w t) : ExposesRows (l.forms s ps) := by
  intro q n qs tag
  rcases tag with ⟨r, part, hr, hd, tag⟩ | extra
  · rcases tag with ((ref | call) | lit) | ((inline | (pat | ctor) | vec) | data | sugar)
    · cases ref; trivial
    · cases call; trivial
    · cases lit <;> trivial
    · cases inline <;> trivial
    · exact pattern _ pat
    · cases ctor; trivial
    · cases vec <;> trivial
    · cases data with
      | split child path => rcases child with ⟨span, e⟩; cases path <;> trivial
      | ctor | get | record => trivial
    · obtain ⟨ls, Γ, e, a⟩ := q
      cases sugar <;> trivial
  · cases extra with
    | pat _ _ _ pat => exact pattern _ pat
    | action _ _ _ _ tag => obtain ⟨ls, Γ, e, a⟩ := q; cases tag <;> trivial

end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Proofs
