module

public import Silmaril.Logic.Lem.NameRestriction.Binders
public import Silmaril.Logic.Lem.Elaboration.World.Thms

import Silmaril.Proofs.Logic.Lem.Numeric.Names

/-! # Restricted binders at every specialization of a linked family -/

public section
namespace Silmaril.Logic.Lem.NameRestriction
open Elaboration Core

variable {rs : Table} {ns : Namespace} {n : Nat}

theorem FamilySafe.lambda {a b : Ty n} {p rest body x ann} (spell : simple p = some (x, ann))
    (h : FamilySafe rs ns (.arr a b) (.lambda (p :: rest) body)) :
    Allowed rs a x.val ∧ FamilySafe rs ns b (curry rest body).val := by
  cases h with
  | tail bad => cases bad
  | lam hx _ allowed more => cases Option.some.inj (spell.symm.trans hx); exact ⟨allowed, more⟩

variable {w v z : World} {s : Scope} {sp : Surface.Span} {ts : Surface.Targets}
    {b : Surface.Binding Surface.Expr} {pub : Publication} {x : Surface.Name} {rhs : Surface.Expr}

theorem CodeOK.family {jobs} {code : Code w jobs v} (ok : CodeOK rs code)
    (after : Extension v z) (job : Job.install s ⟨sp, .value (.plain ts b)⟩ pub ∈ jobs)
    (shape : bindingRhs b = some (x, rhs)) :
    pub = {families := [x.val]} ∧
    ∃ f, z.familyAt (s.key x.val) = some f ∧ FamilyOK rs s.visible rhs f.profile :=
  Proofs.family ok after job shape

/-- Tie the inventory to an actual job and the file's complete
visible table. The installed profile survives all subsequent extensions. -/
theorem family_checked {t reg src} (file : TypedFile t reg w src v)
    (after : Extension v z) (job : Job.install s ⟨sp, .value (.plain ts b)⟩ pub ∈ file.jobs)
    (shape : bindingRhs b = some (x, rhs)) (visible : nameRules reg src file.jobs ≠ []) :
    pub = {families := [x.val]} ∧
    ∃ f, z.familyAt (s.key x.val) = some f ∧ FamilyOK (nameRules reg src file.jobs) s.visible rhs f.profile :=
  (file.namesOK visible).family after job shape

end Silmaril.Logic.Lem.NameRestriction
