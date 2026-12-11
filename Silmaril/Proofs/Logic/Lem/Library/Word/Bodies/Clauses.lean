module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Defs

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open Core Elaboration Recursion.Spine Shallow

private theorem value_cast {D : TypeModel} {F : Fragment} (M : @Model D F)
    {p r : Signature} (h : p = r) (u : Body F p.scheme) :
    cast (congrArg (Site.carrier D) h.symm)
      (@Term.value _ D _ _ M (cast (congrArg (fun x : Signature => Body F x.scheme) h) u)
        (fun _ => ⟨Bool,false⟩)) = @Term.value _ D _ _ M u (fun _ => ⟨Bool,false⟩) := by
  cases h; rfl

theorem clause {base} {s : Representation.Shapes (Scalar.types base)} {t} (v : Site s t)
    (b : Recursion.Source.Binding) (a : Ty 0) (signed : Bool) (h : (v.recur b a signed).toOption.isSome)
    (hb : (success _ h).val.1.elt = .bool) (xs : List Bool) :
    Site.clause (success _ h).val hb xs (v.eval (v.folded b a signed h)) := by
  let _ := Scalar.types base
  let q := (success _ h).val
  have hd := (v.world.dataIncludes v.enabled v.types).agrees
  have hl := (v.world.listsIncludes v.enabled v.types).agrees
  have dd : v.runtime.reduct v.world.data = Data.model := by
    rcases v with ⟨w,hr,he,ops⟩; cases w; cases he; exact hd
  have ll : v.runtime.reduct v.world.lists = Core.Lists.model := by
    rcases v with ⟨w,hr,he,ops⟩; cases w; cases he; exact hl
  have e := (q.1.valid_iff _).mp (q.2.valid v.runtime)
  rw [← q.2.body_eq _ _ _ dd ll] at e
  unfold Site.clause Site.eval Site.folded
  dsimp only
  erw [value_cast v.runtime (Site.spec_eq q) (q.2.body _ _)]
  exact e _ _

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
