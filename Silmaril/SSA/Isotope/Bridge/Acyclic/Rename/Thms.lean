module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Rename.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Rename

/-! # Typed renaming of structured acyclic λSSA: commutation

- `Code.ofLetCase_rename`: reifying a renamed derivation is renaming the
  reified code;
- `Code.toSSA_rename` / `Code.guardedSSA_rename`: the λSSA readings commute
  with renaming, along any variable map agreeing with the renaming in scope
  (through every `let`, `let₂`, `case` arm and `join` block binder, where the
  map is lifted);
- `natRename_ren`: the λSSA variable map of a typed renaming is a typed λSSA
  renaming of the input contexts.
-/

public section

universe u v

namespace Silmaril.Isotope.LambdaSSA.Acyclic

open LetCase.LocallyNameless

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

theorem Code.ofLetCase_rename {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (ρ : BoundCtx.Renaming β δ) {t : LetCase.LocallyNameless.Tm Empty Φ n} {A : τ}
    (d : Derivation Φ (.nil : Ctx Empty τ) β t A) :
    ofLetCase (d.rename ρ) = (ofLetCase d).rename ρ :=
  Code.ofLetCase_rename_proof ρ d

theorem Code.toSSA_rename {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {A : τ}
    (ρ : BoundCtx.Renaming β δ) (r : Nat → Nat) (hρ : ∀ i, (ρ.toFun i).val = r i.val)
    (c : Code Φ β A) (exit : Nat) :
    (c.rename ρ).toSSA exit = (c.toSSA exit).renameVars r :=
  Code.toSSA_rename_proof ρ r hρ c exit

omit [TypeFormers τ] in
theorem natRename_ren {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (ρ : BoundCtx.Renaming β δ) : Ren β.toList δ.toList (natRename ρ) :=
  Acyclic.natRename_ren_proof ρ

theorem Code.guardedSSA_rename {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {A : τ}
    (ρ : BoundCtx.Renaming β δ) (c : Code Φ β A) (exit : Nat) :
    (c.rename ρ).guardedSSA exit = (c.guardedSSA exit).renameVars (natRename ρ) :=
  Code.guardedSSA_rename_proof ρ c exit

end Silmaril.Isotope.LambdaSSA.Acyclic
