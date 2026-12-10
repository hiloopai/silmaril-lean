module

public import Silmaril.Logic.Lem.Datatype.Extension.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Proofs
open Core

private theorem apply_heq {A B C D : Type} (b : B = D) {f : A → B} {g : C → D}
    {x : A} {y : C} (hf : HEq f g) (hx : HEq x y) : HEq (f x) (g y) := by
  subst D; exact heq_of_eq (congr_heq hf hx)

variable {old : List TypeCtor} {I J : TypeModel} {F : Fragment} {n d : Nat}
  {Γ : Ctx n d} {a : Ty n} (e : Agrees old J I) (hs : SchemesOver old F)
  (M : @Model I F) (δ : TyEnv n)

private theorem global (r : Ref F n) (safe : ∀ i, Supported old (r.args i)) :
    HEq (@Ref.eval _ J _ (e.lift hs M) δ r) (@Ref.eval _ I _ M δ r) := by
  have args : (fun i => @Ty.denote _ J δ (r.args i)) = (fun i => @Ty.denote _ I δ (r.args i)) :=
    funext fun i => e.type_eq (safe i) δ
  unfold Ref.eval
  refine (cast_heq ..).trans (HEq.trans ?_ (cast_heq ..).symm)
  rw [args]
  exact cast_heq ..

theorem lift_eval (t : Term F Γ a) (safe : TermOver old t)
    (ρ : @Env _ _ I δ Γ) (σ : @Env _ _ J δ Γ) (same : ∀ i, HEq (σ i) (ρ i)) :
    HEq (@Term.eval _ J _ (e.lift hs M) δ _ _ _ t σ) (@Term.eval _ I _ M δ _ _ _ t ρ) := by
  induction t with
  | var i => exact same i
  | bool _ => exact HEq.rfl
  | global r => exact global e hs M δ r safe
  | app f x ihf ihx =>
    simp only [Term.eval]
    exact apply_heq (congrArg HOL.Pointed.carrier (e.type_eq safe.1 δ))
      (ihf safe.2.1 ρ σ same) (ihx safe.2.2 ρ σ same)
  | lam t ih =>
    refine Function.hfunext (congrArg HOL.Pointed.carrier (e.type_eq safe.1 δ)) ?_
    intro x y h
    exact ih safe.2 _ _ (Fin.cases h same)

end Silmaril.Logic.Lem.Datatype.Proofs
