module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Scoped.Reselection.Choices

namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Proofs
open Core Lem.Reconstruction.Expression
open Classes.Reconstruction.Linked (qualified namedValues)
variable {t : Surface.Target} {ss : Elaboration.Sources} {d : CrossTarget.Spine t ss}
    {a : CrossTarget.Scheduled.Site d.world} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {e : Surface.ExprNode} {b : Ty ps.length} {ys : Final d}
    {D : TypeModel} (N : @Model D d.world.frag) (δ : TyEnv ps.length)

private theorem uses (u : Tree a.before.lookup a.scope.visible ps (Form a.before a.prior.context a.scope.visible ps)
    ls Γ e b) (ok : u.Meets code (condition a ys)) :
    u.Meets code (Uses a ys N δ (meaning (N.reduct a.through.hom) δ)) := by
  induction u with
  | form op _ ih =>
    refine ⟨?_, fun i => ih i (ok.2 i)⟩
    rcases op with ⟨op, ks⟩
    cases op with
    | call c =>
      intro children ρ
      exact ⟨_, fun i => (supplies ok.1 N δ ρ i _).mpr rfl, rfl⟩
  | var | global | bool | nil => trivial
  | paren _ ih | block _ ih | typed _ _ ih | binop _ ih | cons _ ih | lam _ _ _ ih => exact ih ok
  | app _ _ hx hy | letIn _ _ _ hx hy | pair _ _ hx hy | tuple _ _ hx hy | list _ _ hx hy =>
    exact ⟨hx ok.1, hy ok.2⟩
  | ite _ _ _ hx hy hz => exact ⟨hx ok.1, hy ok.2.1, hz ok.2.2⟩

private theorem agrees (u : Tree a.before.lookup a.scope.visible ps (Form a.before a.prior.context a.scope.visible ps)
    ls Γ e b) (ok : u.Meets code (condition a ys)) {m} (valid : u.Meets code (Uses a ys N δ m)) :
    u.denote (N.reduct a.through.hom) δ m = u.denote (N.reduct a.through.hom) δ (meaning (N.reduct a.through.hom) δ) := by
  induction u with
  | form op children ih =>
    have sub := funext fun i => ih i (ok.2 i) (valid.2 i)
    funext ρ
    rw [Tree.denote, Tree.denote, sub]
    rcases op with ⟨op, ks⟩
    cases op with
    | call c =>
      obtain ⟨ds, good, eq⟩ := valid.1 (fun i => (children i).denote _ δ (meaning (N.reduct a.through.hom) δ)) ρ
      have same := funext fun i => (supplies ok.1 N δ ρ i _).mp (good i)
      rw [eq, same]
      rfl
  | var | global | bool | nil => rfl
  | paren _ ih | block _ ih | typed _ _ ih | binop _ ih | cons _ ih => exact ih ok valid
  | lam _ _ _ ih => funext ρ; rw [Tree.denote, Tree.denote, ih ok valid]
  | app _ _ hx hy | letIn _ _ _ hx hy | pair _ _ hx hy | tuple _ _ hx hy | list _ _ hx hy =>
    funext ρ; rw [Tree.denote, Tree.denote, hx ok.1 valid.1, hy ok.2 valid.2]
  | ite _ _ _ hx hy hz =>
    funext ρ; rw [Tree.denote, Tree.denote, hx ok.1 valid.1, hy ok.2.1 valid.2.1, hz ok.2.2 valid.2.2]

variable {path : Elaboration.Key} {sig : Elaboration.Signature} {needs : List (Requirement sig.params.length)}
    {v : Installed d path sig needs}

public theorem reading (ok : Preserved v) (δ : TyEnv sig.params.length) (xs : Env δ ((qualified sig needs).domains Ty.param))
    (z : Val δ sig.result) :
    let M := N.reduct v.source.origin.site.through.hom
    Denotes v N δ xs z ↔ z = v.body.result.tree.denote M δ (meaning M δ) (namedValues (qualified sig needs) xs) := by
  obtain ⟨ys, kept⟩ := ok
  constructor
  · rintro ⟨rs, m, valid, hz⟩
    have eq : rs = ys := Subtype.ext (rs.property.unique ys.property)
    subst rs
    exact hz.trans (congrFun (agrees N δ _ kept valid) _)
  · intro eq; exact ⟨ys, _, uses N δ _ kept, eq⟩

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Proofs
