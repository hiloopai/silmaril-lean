module

public import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Rows
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Recover the typed constructor instances using uniqueness of inference. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Structural Recursion.Spine
open Recursion (one)
open scoped Shallow
set_option maxRecDepth 60000

noncomputable section
attribute [local irreducible] project Index.origin
variable (isa : Bool)
private theorem sameErase {w ns ps ls Γ e a} (r : Elaboration.Check (Synth w ns ps ls Γ e)) (l)
    (ok : r.toOption.isSome) (ok' : (r.bind (requireType l a)).toOption.isSome) :
    (Shallow.success (r.bind (requireType l a)) ok').val.term.erase =
      (Shallow.success r ok).val.2.term.erase := by
  cases r with
  | error e => cases ok
  | ok v =>
    obtain ⟨b, u⟩ := v
    by_cases h : b = a
    · subst b
      simp only [Except.bind, requireType, Shallow.success]
      rfl
    · simp [Except.bind, requireType, h, reject, Except.toOption] at ok'

def nothingRef : Ref (world isa).frag 1 := ⟨_, (nothing isa).symbol, Ty.param⟩

def justRef : Ref (world isa).frag 1 := ⟨_, (just isa).symbol, Ty.param⟩

theorem nothing_type : (nothingRef isa).type = result :=
  show ctorTy.subst Ty.param = result from by decide +kernel

theorem just_type : (justRef isa).type = elt.arr result :=
  show (elt.arr ctorTy).subst Ty.param = _ from by decide +kernel

def nilTerm : Term (world isa).frag (one indexType) indexType :=
  .lam (.lam ((nothingRef isa).term (nothing_type isa)))

def justTerm : Term (world isa).frag ctx result := .app ((justRef isa).term (just_type isa)) (.var 2)

private theorem sameChecked {n d F} {a : Ty n} {Γ : Ctx n d} {v w : Term F Γ a}
    (e : Inference.Expr F d) (ok : (Inference.check Γ e a).isSome)
    (hv : Inference.forget v.erase = e) (hw : Inference.forget w.erase = e) : v = w := by
  have un := ((Inference.check_isSome_iff _ _ _).mp ok).2
  exact Option.some.inj (((Inference.check_eq_some_iff _).mpr ⟨hv, un⟩).symm.trans
    ((Inference.check_eq_some_iff _).mpr ⟨hw, un⟩))

theorem base_eq : base isa = nilTerm isa := by
  have eq : (checkedBase isa).val.term.erase = (rawBase isa).val.2.term.erase :=
    sameErase (ps := ["a"]) (a := indexType) (nilSynth isa) (Index.origin isa).split.base.span _ _
  apply sameChecked (.lam (.lam (.global (nothing isa).symbol))) (by cases isa <;> lem_rfl)
  · rw [base_term, eq, base_erase]
  · simp only [nilTerm, Term.erase, Ref.erase_term, Inference.forget]
    rfl

theorem yes_eq : yes isa = justTerm isa := by
  have eq : (checkedJust isa).val.term.erase = (synthJust isa).val.2.term.erase :=
    sameErase (ps := ["a"]) (a := elt.arr result) (raw isa (ctorHead isa) (elt.arr result))
      (ctorHead isa).span _ _
  apply sameChecked (.app (.global (just isa).symbol) (.var 2)) (by cases isa <;> lem_rfl)
  · rw [erase_yes, eq, Inference.forget, forget_just]
    rfl
  · simp only [justTerm, Term.erase, Ref.erase_term, Inference.forget]
    rfl

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
