module

public import Silmaril.Logic.Lem.Pattern.Partial.Thms
public import Silmaril.Logic.HOL4.FromLem.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Terms

/-! # Transport the ordered source result to HOL4 and Isabelle/HOL -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial
open Core

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n : Nat} {l : Locals n} {a r : Ty n} {cs : List (Clause M l a r)}
  {u : Term F l.ctx a} {t : Term F l.ctx r}

open HOL4.FromLem in
/-- Standard carriers and agreement at the used instances suffice. The
source law can come from `Step` or from any other completion. -/
theorem Returns.hol4_iff {ops : HOL4.TypeOps} {S : HOL4.Signature ops} {B : Library ops}
    {N : HOL4.Model S} {g : Globals B F S n} (std : Standard B N.families)
    (σ : Fin n → HOL4.Ty ops 0) (ok : OnUses (Globals.AgreesAt g M N σ) t)
    {Δ : List (HOL4.Ty ops n)} (v : Slots B l.ctx Δ) (ρ : Env (params N.families σ) l.ctx)
    (η : HOL4.Env N.families (Δ.map (HOL4.Fam.subst σ)))
    (vars : ∀ i, HEq ((HOL4.Term.var ((v i).subst σ)).denote N η) (ρ i))
    {d y : Val (params N.families σ) r}
    (h : Returns _ ρ (u.eval M _ ρ) cs d (t.eval M _ ρ)) :
    HEq (((translateWith g t v).subst σ).denote N η) y ↔ Returns _ ρ (u.eval M _ ρ) cs d y :=
  let e := eval_with std σ t ok v ρ η vars
  ⟨fun k => eq_of_heq (e.symm.trans k) ▸ h, fun k => e.trans (heq_of_eq (h.unique k))⟩

open ToIsabelle in
theorem Returns.isabelle_iff {f : Frame F n} {k : Nat} (fit : f.Fits k t)
    {δ : TyEnv n} {ρ : Env δ l.ctx} {τ : HOLLight.TypeValuation.{0}}
    (ν : HOLLight.FreeEnv (f.model M δ) τ) {η : HOLLight.BoundEnv (f.model M δ) τ (ctx f.types l.ctx)}
    (vars : f.Related M δ τ η ρ) {d y : Val δ r}
    (h : Returns δ ρ (u.eval M δ ρ) cs d (t.eval M δ ρ)) :
    HOLLight.Eval (f.model M δ) τ ν η fit.checked.term (ty f.types r) (encode I δ τ fit.result y) ↔
      Returns δ ρ (u.eval M δ ρ) cs d y :=
  (fit.eval_iff ν vars y).trans ⟨fun e => e.symm ▸ h, fun k => k.unique h⟩

end Silmaril.Logic.Lem.Pattern.Partial
