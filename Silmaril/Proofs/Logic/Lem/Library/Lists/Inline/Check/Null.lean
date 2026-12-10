module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Null.Defs
import Silmaril.Logic.Lem.Classes.Dictionary.Thms

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check.Proofs
open Core Elaboration Literal
variable {w : World} {k : Key}

theorem selected (hw : w.rules.isSome) (f : Factory w k) (e : Equality w) (eq : Closed w.frag methodTy)
    (rest : Closed w.frag restTy) (he : @Term.value _ w.types _ _ w.runtime eq = e.value)
    (hf : @Term.value _ w.types _ _ w.runtime (withFirst w eq rest) = f.value) :
    @Term.value _ w.types _ _ w.runtime (selectedEq f) = @Term.value _ w.types _ _ w.runtime (atList e) := by
  let _ := w.types
  funext δ
  unfold selectedEq Term.value
  erw [Classes.Dictionary.project_eval w.runtime δ _ w.data (w.dataLaw hw)]
  let τ : TyEnv 1 := fun _ => elt.list.denote δ
  change Classes.Dictionary.get (ts := fun _ : Fin 2 => Basic.cmpTy elt) τ (f.value τ) 0 = e.value τ
  rw [← hf, ← he]
  simp only [withFirst, Term.value, Term.eval]
  erw [Term.eval_map, w.dataLaw hw]
  rfl

private theorem isEmpty (p : NullImports w) (hw : w.rules.isSome) (δ : TyEnv 1) :
    @Term.value _ w.types _ _ w.runtime (p.source hw) δ = List.isEmpty := by
  let _ := w.types
  funext xs
  simp only [NullImports.source, Pattern.branch, Term.value, Term.eval, Term.eval_map,
    w.dataLaw hw, p.patterns.agrees]
  cases xs <;> rfl

theorem nullSteps (p : NullImports w) (hw : w.rules.isSome) (g : Empty w) (e : Equality w)
    (hg : @Term.value _ w.types _ _ w.runtime (p.source hw) = g.value)
    (he : @Term.value _ w.types _ _ w.runtime (p.structural hw) = e.value)
    (eq : Closed w.frag (Basic.cmpTy elt.list))
    (h : @Term.value _ w.types _ _ w.runtime eq = @Term.value _ w.types _ _ w.runtime (atList e)) :
    Evidence w.frame g.term (null w.lists eq) := by
  let _ := w.types
  apply Evidence.null
  refine ⟨w.listsLaw hw, fun δ => ?_⟩
  have src : g.value δ = List.isEmpty := (congrFun hg.symm δ).trans (isEmpty p hw δ)
  refine ⟨congrFun src [], fun x xs => congrFun src (x :: xs), fun xs => ?_⟩
  change eq.value w.runtime δ xs [] = true ↔ xs = []
  erw [h]
  change e.value (fun _ => elt.list.denote δ) xs [] = true ↔ xs = []
  rw [← he]
  exact Basic.structural_law _ p.full (fun _ => elt.list.denote δ) xs []

end Silmaril.Logic.Lem.Library.Lists.Inline.Check.Proofs
