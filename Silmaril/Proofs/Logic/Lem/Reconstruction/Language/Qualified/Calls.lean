module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Calls
import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Proofs
open Core Expression Elaboration
variable {g : Store} {w v : World} {f : Hom (fragment g) w.frag}

theorem after (h : Fits w f) (e : Extension w v) : Fits v (f.comp e.hom) := by
  intro s x
  have hp := h s x
  cases x with
  | family _ _ _ ν ok =>
    obtain ⟨a, ha, he⟩ := hp
    exact ⟨a.comp e.hom, e.family ha, congrArg (e.hom _) he⟩
  | value | method | factory | lengthFactory => exact e.lookup hp

variable {D : TypeModel} {F : Fragment} {ns : Namespace} {ps ls : List String}
    {n : Nat} {Γ : Ctx n ls.length} {ws : List (String × Nat)}

theorem ref_eval (M : @Model D F) (δ : TyEnv n) (ρ : Env δ Γ)
    (r : Ref F n) {a} (h : r.type = a) :
    (r.term h).eval M δ ρ = (h ▸ r.eval M δ : Val δ a) := by cases h; rfl

theorem arg_eval (M : @Model D (fragment g)) (δ : TyEnv n) (ρ : Env δ Γ)
    {r} (x : Argument g ls Γ ws r) : x.term.eval M δ ρ = x.value M δ ρ := by
  cases x with
  | ordinary _ _ d => exact d.eval M δ ρ
  | bound _ _ _ _ h => cases h; rfl
  | instanceDef h reg _ eq => exact ref_eval M δ ρ ⟨_, .lengthFactory _ _ _ h reg, Fin.elim0⟩ eq

theorem realizes (f : Hom (fragment g) F) (M : @Model D F) (δ : TyEnv ps.length)
    (ok : Condition (Form g ns ps ws) F) :
    Realizes M δ (code f) ok (meaning (M.reduct f) δ) := by
  rintro _ _ _ ⟨u, _, _, _, args⟩ _ _
  funext ρ
  unfold code meaning
  rw [Term.eval_map, Term.eval_apps, ref_eval]
  exact congrArg _ (funext fun i => arg_eval (M.reduct f) δ ρ (args i))

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Proofs
