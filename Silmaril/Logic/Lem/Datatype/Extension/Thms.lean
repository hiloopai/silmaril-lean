module

public import Silmaril.Logic.Lem.Datatype.Extension.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Extension

/-! # Conservativity for old expressions across simultaneous type installation -/

public section
namespace Silmaril.Logic.Lem.Datatype
open Core

theorem Agrees.eval_lift {old : List TypeCtor} {I J : TypeModel} {F : Fragment} {n d : Nat}
    {Γ : Ctx n d} {a : Ty n} (e : Agrees old J I) (hs : SchemesOver old F)
    (M : @Model I F) (δ : TyEnv n) (t : Term F Γ a) (safe : TermOver old t)
    (ρ : @Env _ _ I δ Γ) (σ : @Env _ _ J δ Γ) (same : ∀ i, HEq (σ i) (ρ i)) :
    HEq (@Term.eval _ J _ (e.lift hs M) δ _ _ _ t σ) (@Term.eval _ I _ M δ _ _ _ t ρ) :=
  Proofs.lift_eval e hs M δ t safe ρ σ same

namespace Group.Checked

variable {H : Header} {G : Group H} (ok : G.Checked) {I : TypeModel}
  {F : Fragment} (hs : SchemesOver H.old F) (M : @Model I F) {n d : Nat}
  {Γ : Ctx n d} {a : Ty n} (δ : TyEnv n)

/-- Pointwise equal environments suffice. Old globals retain their given meanings. -/
theorem eval_extend (t : Term F Γ a) (safe : TermOver H.old t)
    (ρ : @Env _ _ I δ Γ) (σ : @Env _ _ (ok.install I) δ Γ) (same : ∀ i, HEq (σ i) (ρ i)) :
    HEq (@Term.eval _ (ok.install I) _ (ok.extend hs M) δ _ _ _ (t.map Hom.left) σ)
      (t.eval M δ ρ) := by
  let _ := ok.install I
  rw [extend, Term.eval_left]
  exact (ok.agrees I).eval_lift hs M δ t safe ρ σ same

/-- Old contexts have a canonical transport satisfying the environment premise. -/
def liftEnv (safe : ∀ i, Supported H.old (Γ i)) (ρ : @Env _ _ I δ Γ) :
    @Env _ _ (ok.install I) δ Γ :=
  fun i => cast (congrArg HOL.Pointed.carrier ((ok.agrees I).type_eq (safe i) δ).symm) (ρ i)

theorem eval_liftEnv (t : Term F Γ a) (safe : TermOver H.old t)
    (ctx : ∀ i, Supported H.old (Γ i)) (ρ : @Env _ _ I δ Γ) :
    HEq (@Term.eval _ (ok.install I) _ (ok.extend hs M) δ _ _ _
      (t.map Hom.left) (ok.liftEnv δ ctx ρ)) (t.eval M δ ρ) :=
  ok.eval_extend hs M δ t safe ρ _ (fun _ => cast_heq ..)

end Group.Checked
end Silmaril.Logic.Lem.Datatype
