module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Signature

public section

namespace Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational

open CategoryTheory
open _root_.SSA.Indexed.MLIR.Regions.Relational
open Silmaril.MLIR.Institution (Model Assignment)
open Silmaril.SSA.CalculusInstitution

variable {S T : Silmaril.MLIR.Institution.Signature false} {n : Nat}

-- Keep the object with its encoding. This allows induction on an arity
-- without erasing the sort dependency of the packed function type.
private abbrev Codec (A : Type) := Σ B : Type, A ≃ B

private def code (V : S.Ty → Type) (Γ : Fin n → S.Ty) : Codec (Assignment V Γ) :=
  ⟨_, fields V Γ⟩

private def prepend (A : Fin (n + 2) → Type) (c : Codec (∀ i, Fin.tail A i)) :
    Codec (∀ i, A i) :=
  ⟨_, (Fin.consEquiv A).symm.trans ((Equiv.refl _).prodCongr c.2)⟩

private theorem code_reduct (f : S ⟶ T) (M : Model T) (Γ : Fin n → S.Ty) :
    code (M.reduct f).carrier Γ = code M.carrier (f.sort ∘ Γ) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih => exact congrArg (prepend (M.carrier ∘ f.sort ∘ Γ)) (ih (Fin.tail Γ))

private def arrow {A B : Type} (g : A → B) (e : Codec A × Codec B) : e.1.1 ⟶ e.2.1 :=
  ↾fun x => e.2.2 (g (e.1.2.symm x))

theorem interp_reduct (f : S ⟶ T) (M : Model T) :
    interp (M.reduct f) = Freyd.restrict (sigMap f) (interp M) := by
  apply Freyd.interp_ext
  · rfl
  · intro o
    let g x := M.op (f.symbol o.op) x (fun r => Fin.elim0 r)
    exact (congr_arg_heq (arrow g) (congrArg₂ Prod.mk
      (code_reduct f M o.profile.operand) (code_reduct f M o.profile.result))).trans
        (Freyd.restrict_pop (sigMap f) (interp M) o).symm
  · exact fun e => Empty.elim e

end Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational
