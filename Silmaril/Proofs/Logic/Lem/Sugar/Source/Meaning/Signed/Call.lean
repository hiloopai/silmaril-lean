module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Call

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Proofs
open Core Elaboration Reconstruction.Expression

variable {t : Surface.Target} {p : Lem.Standard.Prepared t} {r : Rules}
    {inc : Component p.rules r p.types} {jobs : List Job} {file : String}
    {w : World} {ns : Namespace} {ps : List String}

theorem keys_heq {h : Header jobs file ns ps} {q : Site ps} (u : Focus w h q) :
    HEq u.keys u.scope.keys := by
  obtain ⟨ls, Γ, e, a⟩ := q
  obtain ⟨⟨xs, Δ, keys⟩, path, names, carriers⟩ := u
  change xs = ls at names
  subst xs
  have eq : Δ = Γ := List.ofFn_injective carriers
  subst Δ
  exact heq_of_eq (Shape.Locals.forward_self (ls := ls) (δ := keys))

theorem licensed : Licensed w ns (X := Form p inc jobs file w ns ps) code ready := by
  intro q n qs tag cs _ children
  cases tag with
  | call hr _ _ c seen =>
    let i := p.classes.trans inc
    have a := c.application cs seen
    refine (Elaboration.Checked.adaptStep _ (c.operands.premises cs) hr
      (i.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.mk w hr i.notes a)) ?_).lowers
    intro child mem
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    exact children j

theorem realizes {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length)
    (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form p inc jobs file w ns ps) M δ code ready (meaning M δ) := by
  intro q n qs tag cs _
  cases tag with
  | call _ _ _ c _ =>
    funext ρ
    refine (c.operands.eval_apply _ cs M δ ρ).trans ?_
    rw [c.ref.dicts.eval hd]
    rfl

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Proofs
