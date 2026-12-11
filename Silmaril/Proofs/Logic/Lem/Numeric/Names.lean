module

public import Silmaril.Logic.Lem.NameRestriction.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Thms

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Elaboration
variable {rs : Table}
variable {w v z : World} {s : Scope} {sp : Surface.Span} {ts : Surface.Targets}
    {b : Surface.Binding Surface.Expr} {pub : Publication} {x : Surface.Name} {rhs : Surface.Expr}

theorem family {jobs} {code : Code w jobs v} (ok : CodeOK rs code)
    (after : Extension v z) (job : Job.install s ⟨sp, .value (.plain ts b)⟩ pub ∈ jobs)
    (shape : bindingRhs b = some (x, rhs)) :
    pub = {families := [x.val]} ∧
    ∃ f, z.familyAt (s.key x.val) = some f ∧ FamilyOK rs s.visible rhs f.profile := by
  induction code with
  | done => cases job
  | defn _ _ _ _ _ ih | claim _ _ ih =>
    exact ih ok.2 after ((List.mem_cons.mp job).resolve_left (by simp))
  | install i _ rest ih =>
    rcases List.mem_cons.mp job with eq | mem
    · cases eq
      rcases ok.1 with no | ⟨_, _, _, _, f, node, spell, hp, _, found, _, safe⟩
      · cases no
      cases node
      cases Option.some.inj (shape.symm.trans spell)
      exact ⟨hp, _, (rest.extension.comp after).family found, safe⟩
    · exact ih ok.2 after mem

end Silmaril.Logic.Lem.NameRestriction.Proofs
