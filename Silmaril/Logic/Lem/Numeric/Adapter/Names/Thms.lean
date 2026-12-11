module

public import Silmaril.Logic.Lem.NameRestriction.Binders
public import Silmaril.Logic.Lem.Numeric.Vector.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Thms

import Silmaril.Proofs.Logic.Lem.Numeric.Names

/-! # Name restrictions on vector operands and linked numeric families -/

public section
namespace Silmaril.Logic.Lem.NameRestriction
open Elaboration Core

variable {rs : Table} {ns : Namespace} {n : Nat}

section
variable {F : Fragment} {ls : List String} {Γ : Ctx n ls.length}

/-- A lowered index or slice checks every site in the operand, even
when the selected interval is empty. Bounds belong to length syntax. -/
theorem Safe.access_iff {src : Surface.Expr} {lo hi} {op : Ref F n} {u : Linked F n ls.length} :
    Safe rs ns ls Γ (.access src lo hi) (.app (.global op) u) ↔ Safe rs ns ls Γ src.val u :=
  Proofs.access_iff

/-- Checking the actual literal constructed by the numeric hook is
equivalent to checking every written element at its own lowering. -/
theorem Safe.vector_iff (f : Hom Numeric.Vector.fragment F) (a : Ty n) (xs : List Surface.Expr)
    (us : Fin xs.length → Term F Γ a) :
    Safe rs ns ls Γ (.vector xs) (Numeric.Vector.build f a xs.length us).erase ↔
      ∀ i, Safe rs ns ls Γ (xs.get i).val (us i).erase :=
  Proofs.vector_iff f a xs us
end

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
