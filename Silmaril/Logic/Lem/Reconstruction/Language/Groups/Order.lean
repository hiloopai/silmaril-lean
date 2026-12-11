module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Members
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Permutation
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Body
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Permutation

/-! # From nominal requirements to dictionary arguments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core
variable {n d k : Nat} {ps : List String} {D : TypeModel} {F : Fragment}

theorem Permutation.eval {Γ : Ctx n d} {Δ : Ctx n k} (p : Permutation Γ Δ) {a : Ty n}
    (M : @Model D F) (δ : TyEnv n) (t : Term F Fin.elim0 (Ty.arrows Γ a)) :
    (p.code t).value M δ = p.values δ (t.value M δ) :=
  Proofs.permutation p M δ t

/-- A reference to the original public symbol, eta-expanded only
over the hidden inputs. -/
def Permutation.ref {Γ : Ctx n d} {Δ : Ctx n k} (p : Permutation Γ Δ) {a t : Ty n}
    (c : F.Const ⟨n, t⟩) (eq : t = Ty.arrows Γ a) : Term F Fin.elim0 (Ty.arrows Δ a) :=
  p.code ((Ref.mk _ c Ty.param).term (t.subst_id.trans eq))

theorem Permutation.ref_value {Γ : Ctx n d} {Δ : Ctx n k} (p : Permutation Γ Δ) {a t : Ty n}
    (c : F.Const ⟨n, t⟩) (eq : t = Ty.arrows Γ a) (M : @Model D F) (δ : TyEnv n) :
    (p.ref c eq).value M δ = p.values δ (eq ▸ M _ c δ) := by
  rw [ref, eval]; cases eq
  exact congrArg (p.values δ) (eq_of_heq ((Ref.mk _ c Ty.param).eval_term _ M δ _))

private theorem mapped {α} (ds : List α) (f : α → String × Ty n) (i : Fin ds.length) :
    Pattern.Locals.ctx (ds.map f) (i.cast (List.length_map _).symm) = (f (ds.get i)).2 := by
  rw [Pattern.Locals.ctx_get]
  simp [List.get_eq_getElem]

def Requirements.permutation (h : Requirements ps k) (ts : Ctx ps.length k) (i : Fin k) :
    Permutation ((h.spec ts i).domains Ty.param) ((Members.qualified ts h).dicts ()).ctx where
  pick := (h.order.pick i).trans (finCongr (List.length_map _).symm)
  layout j := by exact (mapped _ _ _).trans (congrArg (fun r => r.goal.dict) (h.order.same i j))

def Sized.permutation (h : Sized ps k) (v : (Members.sized h).Index) (i : Fin k) :
    Permutation (Qualified.domains (h.spec i) v.val) ((Members.sized h).dicts v).ctx where
  pick := (h.order.pick i).trans (finCongr (List.length_map _).symm)
  layout j := by exact (mapped _ _ _).trans (congrArg (fun r => r.2.erase v.val) (h.order.same i j))

end Silmaril.Logic.Lem.Reconstruction.Language.Groups
