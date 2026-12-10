module

public import Silmaril.Logic.HOL4.FromLem.Assertion.Thms
public import Silmaril.Logic.HOL4.Examples
public import Silmaril.Logic.Lem.Core.Families.Examples

@[expose] public section

/-! # Linking Lem's `Function.flip` and borrowing a quantified certificate -/

namespace Silmaril.Logic.HOL4.FromLem.Examples

open Lem HOL4.Examples

variable {O : TypeOps} (B : Library O) {types : Core.TypeModel}

def flipType : Core.Scheme :=
  ⟨3, .arr (.arr (.param 0) (.arr (.param 1) (.param 2)))
    (.arr (.param 1) (.arr (.param 0) (.param 2)))⟩

def empty : Core.Fragment := ⟨fun _ => Empty⟩
def emptyModel : Core.Model empty := fun _ c => nomatch c

def emptyLink : Link B empty (Signature.empty O) where
  key _ c := nomatch c
  covers _ c := nomatch c
  declared _ c := nomatch c

def flipBody : Core.Term empty Fin.elim0 flipType.body :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))

theorem flip_translates : closed (emptyLink B) flipBody = (cDef (O := O)).rhs := rfl

inductive FunctionSym : Core.Scheme → Type where
  | flip : FunctionSym flipType

def functions : Core.Fragment := ⟨FunctionSym⟩

def model : Core.Model functions
  | _, .flip, _ => fun f x y => f y x

def link : Link B functions (cDef (O := O)).target where
  key _ _ := ⟨"combin", "C"⟩
  covers | _, .flip => (flipScheme (O := O)).covers
  declared | _, .flip => cDef.declared

theorem injective : Function.Injective (link B).name := by
  rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _
  rfl

/-- The local wrapper calls the imported constant. -/
def swapBody : Core.Term functions Fin.elim0 flipType.body :=
  .lam (.app (.global ⟨flipType, FunctionSym.flip, Core.Ty.param⟩) (.var 0))

theorem swap_translates :
    definition (link B) ⟨"switch", "swap_args"⟩ (by decide) rfl flipType
      (flipScheme (O := O)).covers swapBody = swap := rfl

theorem swap_checked :
    definition? (link B) ⟨"switch", "swap_args"⟩ (by decide) rfl flipType
      (flipScheme (O := O)).covers swapBody.erase = some swap := by
  unfold definition?
  rw [(Core.Linked.check_eq_some_iff swapBody).2 rfl]
  rfl

example : definition? (link B) ⟨"switch", "swap_args"⟩ (by decide) rfl flipType
    (flipScheme (O := O)).covers (.app (.bool true) (.bool false)) = none := rfl

theorem flip_agrees (H : Families O) (std : Standard B H) :
    Agrees (link B) (model (types := types)) (cDef.expand (Model.empty H)) := by
  rintro _ ⟨⟩ σ
  have e := (cDef.equation_iff _ σ).mp (cDef.expand_models (Model.empty H) σ)
  exact (heq_of_eq e).trans (closed_agrees (L := emptyLink B) (M := emptyModel)
    (N := (cDef.expand (Model.empty H)).reduct cDef.inclusion) std (fun _ c => nomatch c) σ flipBody)

theorem flip_realized (sep : B.Separated) (T : Core.TypeModel) :
    ∃ H : Families O, @Standard _ T B H ∧
      Agrees (link B) (model (types := T)) (cDef.expand (Model.empty H)) := by
  obtain ⟨H, std⟩ := realize_types sep T
  exact ⟨H, std, flip_agrees B H std⟩

theorem swap_value (H : Families O) (std : Standard B H) (σ : Fin 3 → Ty O 0) :
    HEq (swap.meaning (cDef.expand (Model.empty H)) σ) (swapBody.value model (params H σ)) :=
  closed_agrees std (flip_agrees B H std) σ swapBody

open Core.Examples.Families in
theorem sizes_distinct (sep : B.Separated) : ty B (vectorTy 2) ≠ ty B (vectorTy 3) := by
  intro e
  have eq := sep.named_inj (x := ⟨vec, fun _ => 5⟩) (y := ⟨vec, fun _ => 7⟩) e
  exact (by decide : 5 ≠ 7) (congrFun (eq_of_heq (Sigma.mk.inj eq).2) 0)

/-- Universal closure of `let y = x in true` with `x : 'a`. -/
def assertionExample : Core.Sentence functions :=
  ⟨1, 1, fun _ => .param 0, (Core.Term.var 0).letIn (.bool true)⟩

theorem open_true :
    HOL.openBound (.bool true) (.bv 0 : HOL.Tm (Symbol O) 1) = .bool true := by
  simp [HOL.openBound, HOL.instantiate]

def certificate (P : Parameters B 1) : HOL.Proves HOL.emptyBound []
    (assertion (link B) assertionExample P.args).lower.tm :=
  let hA := (P.args 0).kinded
  .eqOfEqTm (by simp [HOL.TypedHyps]) (.arr hA .boolTy)
    (.lam hA (show HOL.EqTm _ _ (.bool true) _ from
      open_true ▸ .beta (.bool true) (.bv 0) hA (.bool _) (.bv hA rfl)
      (open_true.symm ▸ .bool true)))

theorem borrowed :
    Silmaril.Inst.Institution.Entails Core.institution (S := functions) ∅ assertionExample := by
  obtain ⟨_, B, sep, ⟨P⟩⟩ := exists_library 1
  exact entails_of_proves sep (injective B) ∅ assertionExample P []
    (fun _ h => nomatch h) (certificate B P)

end Silmaril.Logic.HOL4.FromLem.Examples
