module

public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs

/-! # Recover a recorded number printer and preserve its existing body -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Sites
open Core Elaboration
variable {D : TypeModel} {C : Catalogue D} {s : Scope} {w v : World} {pub : Publication}

theorem Records.term {dst x xs rhs}
    (h : Records C w.frame s (.directive (.termRep dst .function ⟨x, []⟩ xs rhs)) pub) :
    ∃ a rep, C.printer (s.key x.val) = some (a, rep) ∧
      s.visible.Resolves [x.val] (s.key x.val) ∧
      (w.lookup (s.key x.val)).map Sigma.fst = some ⟨0, a⟩ ∧
      (w.bodyAt (s.key x.val)).isSome ∧ rep.matches s.visible xs rhs := by
  cases h with
  | termPrinter _ found resolves lookup body _ _ shape =>
    exact ⟨_, _, found, resolves, lookup, body, shape⟩

/-- Even if another component later replaces an inline expansion, the
original definition at this site remains available in the final world. -/
theorem Records.body_after {dst x xs rhs}
    (h : Records C w.frame s (.directive (.termRep dst .function ⟨x, []⟩ xs rhs)) pub)
    (tail : Extension w v) :
    ∃ b c, w.bodyAt (s.key x.val) = some b ∧ v.bodyAt (s.key x.val) = some c ∧
      c.expansion = b.expansion.map tail.hom := by
  obtain ⟨_, _, _, _, _, found, _⟩ := h.term
  obtain ⟨c, hc, eq⟩ := tail.body _ (Option.some_get found).symm
  exact ⟨_, c, (Option.some_get found).symm, hc, eq⟩

theorem Records.absent {x ty} (h : Records C w.frame s (.spec x none ty) pub) :
    w.lookup (s.key x.val) = none ∧ pub.values = [] := by
  cases h with | missing _ _ _ absent => exact ⟨absent, rfl⟩

theorem Records.signature {x ty} (h : Records C w.frame s (.spec x none ty) pub) :
    ∃ a, unavailable C.target (s.key x.val) = some a ∧
      SpecifiesIn s.visible ty ⟨[], a⟩ ∧ pub = Unavailable.specPub x.val none ⟨[], a⟩ := by
  cases h with | missing found _ typed _ => exact ⟨_, found, typed, rfl⟩

end Silmaril.Logic.Lem.Library.Numbers.Sites
