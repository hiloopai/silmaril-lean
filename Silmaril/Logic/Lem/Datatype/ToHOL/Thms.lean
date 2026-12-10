module

public import Silmaril.Logic.Lem.Datatype.Patterns.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

/-! # Generated record operations in the induced internal HOL model -/

public section

namespace Silmaril.Logic.Lem.Datatype.Group
open Core Core.ToHOL

variable {H : Header} {G : Group H} {I : TypeModel} {h : G.Realizes I}
  {F : Fragment} {M : Model F} (f : Pattern.Includes M h.model)
  {n d : Nat} {Γ : Ctx n d} (ν : Sizes H.lengths) (σ : Fin H.params → Ty n)

theorem hol_read_write (r : G.FieldId) (x : Term F Γ ((H.self ν r.index).subst σ))
    (v : Term F Γ ((G.args ν r.index r.record.tag r.slot).subst σ))
    (δ : TyEnv n) (ρ : Env δ Γ) (free : @HOL.FreeEnv _ (families F δ))
    (z : @HOL.DenoteTy _ (families F δ) (ty F ((G.args ν r.index r.record.tag r.slot).subst σ))) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F Γ) free (env F δ ρ)
      (term (read f ν σ r (write f ν σ r x v)).erase) _ z ↔
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F Γ) free (env F δ ρ)
      (term v.erase) _ z := by
  rw [eval_iff, eval_iff, read_write]

end Silmaril.Logic.Lem.Datatype.Group
