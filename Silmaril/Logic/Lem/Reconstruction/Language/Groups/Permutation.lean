module

public import Silmaril.Logic.Lem.Classes.Passing.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Transport
public import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Applying a public member at the group's dictionary order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Indreln.Binders
variable {n d k : Nat} {D : TypeModel} {F : Fragment}

/-- The left telescope belongs to a public scheme. The right telescope
binds the same inputs in the open clause matrix. -/
structure Permutation (Γ : Ctx n d) (Δ : Ctx n k) where
  pick : Fin d ≃ Fin k
  layout : ∀ j, Δ (pick j) = Γ j

namespace Permutation
variable {Γ : Ctx n d} {Δ : Ctx n k} (p : Permutation Γ Δ) (δ : TyEnv n) {a : Ty n}

def ren : Ren Γ Δ := fun j => ⟨p.pick j, p.layout j⟩

def symm : Permutation Δ Γ :=
  ⟨p.pick.symm, fun j => (p.layout _).symm.trans (congrArg Δ (p.pick.apply_symm_apply j))⟩

theorem inverse (xs : @Env _ _ D δ Γ) : p.ren.pull (p.symm.ren.pull xs) = xs := by
  rw [← pull_comp]
  have eq : p.ren.comp p.symm.ren = (fun j => ⟨j, rfl⟩ : Ren Γ Γ) :=
    funext fun j => Subtype.ext (p.pick.symm_apply_apply j)
  rw [eq]; rfl

/-- In particular no public input, including a phantom one, is lost. -/
def arguments : @Env _ _ D δ Δ ≃ Env δ Γ :=
  ⟨p.ren.pull, p.symm.ren.pull, p.symm.inverse δ, p.inverse δ⟩

def values : @Val _ D δ (Ty.arrows Γ a) ≃ Val δ (Ty.arrows Δ a) :=
  (Datatype.uncurried δ Γ a).trans
    ((Equiv.arrowCongr (p.arguments δ).symm (Equiv.refl _)).trans (Datatype.uncurried δ Δ a).symm)

theorem observe (f : @Val _ D δ (Ty.arrows Γ a)) (xs : Env δ Δ) :
    Curried.uncurry δ Δ a (p.values δ f) xs = Curried.uncurry δ Γ a f (p.ren.pull xs) :=
  Curried.uncurry_curry δ Δ a _ xs

def code (t : Term F Fin.elim0 (Ty.arrows Γ a)) : Term F Fin.elim0 (Ty.arrows Δ a) :=
  Classes.abstractArgs Δ (Term.apps (rename (outer Fin.elim0 Δ) t)
    (p.ren.comp (inner Fin.elim0 Δ)).var)

end Permutation
end Silmaril.Logic.Lem.Reconstruction.Language.Groups
