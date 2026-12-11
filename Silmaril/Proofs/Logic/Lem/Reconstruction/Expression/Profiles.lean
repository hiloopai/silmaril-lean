module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Core Elaboration
variable {ps ls : List String} {F : Fragment} {get : Lookup F} {w : World} {ns : Namespace}
    {X Y : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

theorem map_emit (f : X.Map Y) (h : Handler Y (Site.Code w.frag)) (t : Tree w.lookup ns ps X ls Γ e a) :
    (t.mapForms f).emit h = t.emit (h.pull f) := by
  induction t with
  | form op _ ih => exact congrArg (h (f op)) (funext ih)
  | _ => simp_all only [Tree.mapForms, Tree.emit]

theorem map_meets (f : X.Map Y) (h : Handler Y (Site.Code w.frag)) (ok : Condition Y w.frag)
    (t : Tree w.lookup ns ps X ls Γ e a) :
    (t.mapForms f).Meets h ok ↔ t.Meets (h.pull f) (ok.pull f) := by
  induction t with
  | form op cs ih =>
    exact and_congr (iff_of_eq (congrArg (ok (f op)) (funext fun i => map_emit f h (cs i))))
      (forall_congr' ih)
  | _ => simp_all only [Tree.mapForms, Tree.Meets]

theorem map_denote [TypeModel] (M : Model F) (δ : TyEnv ps.length) (f : X.Map Y)
    (h : Handler Y (Site.Value δ)) (t : Tree get ns ps X ls Γ e a) :
    (t.mapForms f).denote M δ h = t.denote M δ (h.pull f) := by
  induction t with
  | form op _ ih => exact congrArg (h (f op)) (funext ih)
  | ite _ _ _ i j k =>
    funext ρ
    simp only [Tree.mapForms, Tree.denote, j, k]
    rw [i]
  | _ => funext ρ; simp_all only [Tree.mapForms, Tree.denote] <;> rfl

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
