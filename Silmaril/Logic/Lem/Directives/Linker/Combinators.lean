module

public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # A supplied interpretation for the four HOL tokens in Function.lem

This example fixes lambda terms for exact spellings. It certifies their
meaning as Core expressions. It makes no claim about an external printer,
kernel name, or ambient theory.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Examples
open Core Elaboration

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d}

def identity (a : Ty n) : Term F Γ (.arr a a) := .lam (.var 0)

def keep (a b : Ty n) : Term F Γ (.arr a (.arr b a)) := .lam (.lam (.var 1))

def comp (a b c : Ty n) : Term F Γ (.arr (.arr b c) (.arr (.arr a b) (.arr a c))) :=
  .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))

def flip (a b c : Ty n) : Term F Γ (.arr (.arr a (.arr b c)) (.arr b (.arr a c))) :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))

inductive Combinator : Surface.ExprNode → (a : Ty n) → Term F Γ a → Prop where
  | id {a} : Combinator (.backend "I") _ (identity a)
  | const {a b} : Combinator (.backend "K") _ (keep a b)
  | compose {a b c} : Combinator (.backend "o") _ (comp a b c)
  | commute {a b c} : Combinator (.backend "combin$C") _ (flip a b c)

variable {D : TypeModel} (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) (a b c : Ty n)

theorem identity_value : (identity a).eval M δ ρ = fun x => x := rfl
theorem keep_value : (keep a b).eval M δ ρ = fun x _ => x := rfl
theorem comp_value : (comp a b c).eval M δ ρ = fun f g x => f (g x) := rfl
theorem flip_value : (flip a b c).eval M δ ρ = fun f x y => f y x := rfl

def combinators : Rules where
  target := .hol
  expression _ _ _ _ _ := Combinator

/-- A hint supplies the type parameters only. The caller checks the full
type, and the directive adapter must still prove the symbol equation. -/
def quotations (D : TypeModel) : Adapter combinators D := fun _ inc => {
  expression w hr _ ns ps _ ls Γ
    | ⟨_, .backend text⟩, some ty =>
      let checked {a : Ty ps.length} (b : Term w.frag Γ a)
          (h : Combinator (.backend text) a b) : Check (Synth w ns ps ls Γ (.backend text)) :=
        .ok ⟨a, Checked.adapt b hr (inc.rules.2.1 _ _ _ _ _ _ _ _ h)⟩
      if h : text = "I" then match ty with
        | .arr a _ => some (checked (identity a) (h.symm ▸ .id))
        | _ => none
      else if h : text = "K" then match ty with
        | .arr a (.arr b _) => some (checked (keep a b) (h.symm ▸ .const))
        | _ => none
      else if h : text = "o" then match ty with
        | .arr (.arr b c) (.arr (.arr a _) _) => some (checked (comp a b c) (h.symm ▸ .compose))
        | _ => none
      else if h : text = "combin$C" then match ty with
        | .arr (.arr a (.arr b c)) _ => some (checked (flip a b c) (h.symm ▸ .commute))
        | _ => none
      else none
    | _, _ => none }

end Silmaril.Logic.Lem.Directives.Linker.Examples
