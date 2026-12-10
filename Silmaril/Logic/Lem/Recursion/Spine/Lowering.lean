module

public import Silmaril.Logic.Lem.Recursion.Spine.Fold
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Fold

/-! # Portability of the nonrecursive definition -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core

variable {n : Nat} {F : Fragment} {a t : Ty n} (e : Arms F a t)
  (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)

theorem Focus.close_eval {I : TypeModel} {d : Nat} {Γ : Ctx n d}
    (p : Focus a t) (u : Term F Γ (.arr (.list a) t)) (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) :
    (p.close u).eval M δ ρ = p.diagonal (u.eval M δ ρ) :=
  Proofs.close M δ p u ρ

/-- At arbitrary carriers the closed definition and the original
equations admit exactly the same fresh interpretations. -/
def Arms.Implements (u : Term F Fin.elim0 t) : Prop :=
  ∀ (I : TypeModel), letI := I
    ∀ (M : Model F), M.reduct data = Data.model → M.reduct lists = Lists.model →
      ∀ v : Model (decl t), e.Valid (M.sum v) ↔ v = (Elaboration.define (s := ⟨n, t⟩) u).model M

variable {e} (q : Compiled e)

theorem Compiled.body_eq {I : TypeModel} (M : Model F)
    (hd : M.reduct data = Data.model) (hl : M.reduct lists = Lists.model) :
    (Elaboration.define (s := ⟨n, t⟩) (q.body data lists)).model M = q.implementation M := by
  funext s c δ
  cases c
  exact Proofs.body M δ q data lists hd hl

theorem Compiled.implements : e.Implements data lists (q.body data lists) := by
  intro I M hd hl v
  rw [q.body_eq data lists M hd hl]
  exact ⟨fun h => q.unique (M.sum v) h, fun h => h.symm ▸ q.valid M⟩

end Silmaril.Logic.Lem.Recursion.Spine
