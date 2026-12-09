module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Rename.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Normalization.Transport.Thms

/-! # Proofs: typed renaming of structured acyclic λSSA -/

public section

universe u v

namespace Silmaril.Isotope.LambdaSSA.Acyclic

open LetCase.LocallyNameless

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

namespace Code

theorem ofLetCase_cast {n : Nat} {β : BoundCtx τ n} {t : LetCase.LocallyNameless.Tm Empty Φ n} {A B : τ}
    (h : A = B) (d : Derivation Φ (.nil : Ctx Empty τ) β t A) :
    ofLetCase (h ▸ d) = h ▸ ofLetCase d := by
  subst h; rfl

theorem br_cast {n : Nat} {δ : BoundCtx τ n} {t : LetCase.LocallyNameless.Tm Empty Φ n} {A B : τ}
    (h : A = B) (d : Derivation Φ (.nil : Ctx Empty τ) δ t A) :
    (h ▸ Code.br ⟨t, d⟩ : Code Φ δ B) = Code.br ⟨t, h ▸ d⟩ := by
  subst h; rfl

theorem ofLetCase_rename_proof {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (ρ : BoundCtx.Renaming β δ) {t : LetCase.LocallyNameless.Tm Empty Φ n} {A : τ}
    (d : Derivation Φ (.nil : Ctx Empty τ) β t A) :
    ofLetCase (d.rename ρ) = (ofLetCase d).rename ρ := by
  induction d generalizing m with
  | fv h => exact nomatch ‹Empty›
  | @bv n β i =>
    exact (ofLetCase_cast (ρ.typed i)
      (Derivation.bv (Φ := Φ) (Γ := .nil) (β := δ) (ι := ρ.toFun i))).trans (br_cast _ _)
  | let₁ a b iha ihb => exact congrArg₂ Code.join (iha ρ) (ihb (ρ.up _))
  | let₂ a b _ ihb => exact congrArg (Code.let₂ _) (ihb _)
  | case e l r _ ihl ihr => exact congrArg₂ (Code.case _) (ihl _) (ihr _)
  | _ => rfl

theorem toSSA_rename_proof {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {A : τ}
    (ρ : BoundCtx.Renaming β δ) (r : Nat → Nat) (hρ : ∀ i, (ρ.toFun i).val = r i.val)
    (c : Code Φ β A) (exit : Nat) :
    (c.rename ρ).toSSA exit = (c.toSSA exit).renameVars r := by
  induction c generalizing m r exit with
  | br a => exact congrArg (Region.br exit) (Morphism.CaseSSA.erase_rename _ _ hρ a.1)
  | let₁ a b ih =>
    exact congrArg₂ Region.let₁ (Morphism.CaseSSA.erase_rename _ _ hρ a.1)
      (ih _ _ (Morphism.CaseSSA.up_ren_related hρ) _)
  | let₂ a b ih =>
    exact congrArg₂ Region.let₂ (Morphism.CaseSSA.erase_rename _ _ hρ a.1)
      (ih _ _ (Morphism.CaseSSA.up_ren_related (Morphism.CaseSSA.up_ren_related hρ)) _)
  | case e l r ihl ihr =>
    simp only [Code.toSSA, Code.rename, Operand.rename, Region.renameVars]
    rw [Morphism.CaseSSA.erase_rename _ _ hρ e.1, ihl _ _ (Morphism.CaseSSA.up_ren_related hρ),
      ihr _ _ (Morphism.CaseSSA.up_ren_related hρ)]
  | join e b ihe ihb =>
    show Region.cfg _ 1 _ = Region.cfg _ 1 _
    rw [ihe _ _ hρ]
    congr 1
    funext _
    exact ihb _ _ (Morphism.CaseSSA.up_ren_related hρ) _

end Code

omit [TypeFormers τ] in
theorem natRename_related {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (ρ : BoundCtx.Renaming β δ) (i : Fin n) : (ρ.toFun i).val = natRename ρ i.val := by
  simp [natRename, i.isLt]

omit [TypeFormers τ] in
theorem natRename_ren_proof {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (ρ : BoundCtx.Renaming β δ) : Ren β.toList δ.toList (natRename ρ) := by
  intro i A hi
  have hlt : i < n := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa using this
  have hget := BoundCtx.getElem?_toList β ⟨i, hlt⟩
  have hi' : β.toList[i]? = some A := hi
  rw [show β.toList[i]? = β.toList[(⟨i, hlt⟩ : Fin n).val]? from rfl, hget] at hi'
  show δ.toList[natRename ρ i]? = some A
  rw [← natRename_related ρ ⟨i, hlt⟩, BoundCtx.getElem?_toList, ρ.typed]
  exact hi'

theorem Code.guardedSSA_rename_proof {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {A : τ}
    (ρ : BoundCtx.Renaming β δ) (c : Code Φ β A) (exit : Nat) :
    (c.rename ρ).guardedSSA exit = (c.guardedSSA exit).renameVars (natRename ρ) := by
  unfold Code.guardedSSA
  rw [Code.toSSA_rename_proof ρ _ (natRename_related ρ), Region.renameVars_eq_substVars,
    Region.bindBranchArguments_substVars, ← Region.renameVars_eq_substVars]

end Silmaril.Isotope.LambdaSSA.Acyclic
