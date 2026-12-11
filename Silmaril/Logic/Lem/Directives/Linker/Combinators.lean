module

public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # A supplied interpretation for the HOL and Isabelle tokens in Function.lem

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

def isIdentity (t : Surface.Target) (x : String) : Bool :=
  (t == .hol && x == "I") || (t == .isabelle && x == "id")

inductive Combinator (t : Surface.Target) : Surface.ExprNode → (a : Ty n) → Term F Γ a → Prop where
  | id {a x} : isIdentity t x → Combinator t (.backend x) _ (identity a)
  | const {a b} : (t == .hol) → Combinator t (.backend "K") _ (keep a b)
  | compose {a b c} : (t == .hol || t == .isabelle) → Combinator t (.backend "o") _ (comp a b c)
  | commute {a b c} : (t == .hol) → Combinator t (.backend "combin$C") _ (flip a b c)

variable {D : TypeModel} (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) (a b c : Ty n)

theorem identity_value : (identity a).eval M δ ρ = fun x => x := rfl
theorem keep_value : (keep a b).eval M δ ρ = fun x _ => x := rfl
theorem comp_value : (comp a b c).eval M δ ρ = fun f g x => f (g x) := rfl
theorem flip_value : (flip a b c).eval M δ ρ = fun f x y => f y x := rfl

def combinators (t : Surface.Target) : Rules where
  target := t
  expression _ _ _ _ _ := Combinator t

/-- A hint supplies the type parameters only. Both the linker and
the independent source reader check the entire resulting type. -/
def combinator? (t : Surface.Target) (text : String) (ty : Ty n) :
    Option (Σ a, {b : Term F Γ a // Combinator t (.backend text) a b}) :=
  let checked {a : Ty n} (b : Term F Γ a) (h : Combinator t (.backend text) a b) :=
    (⟨a, b, h⟩ : Σ a, {b : Term F Γ a // Combinator t (.backend text) a b})
  if h : isIdentity t text then match ty with
    | .arr a _ => some (checked (identity a) (.id h))
    | _ => none
  else if h : (t == .hol) ∧ text = "K" then match ty with
    | .arr a (.arr b _) => some (checked (keep a b) (h.2.symm ▸ .const h.1))
    | _ => none
  else if h : (t == .hol || t == .isabelle) ∧ text = "o" then match ty with
    | .arr (.arr b c) (.arr (.arr a _) _) => some (checked (comp a b c) (h.2.symm ▸ .compose h.1))
    | _ => none
  else if h : (t == .hol) ∧ text = "combin$C" then match ty with
    | .arr (.arr a (.arr b c)) _ => some (checked (flip a b c) (h.2.symm ▸ .commute h.1))
    | _ => none
  else none

def quotations (t : Surface.Target) (D : TypeModel) : Adapter (combinators t) D := fun _ inc => {
  expression w hr _ _ _ _ _ Γ
    | ⟨_, .backend text⟩, some ty => do
      let ⟨a, b, h⟩ ← combinator? (F := w.frag) (Γ := Γ) t text ty
      return .ok ⟨a, Checked.adapt b hr (inc.rules.2.1 _ _ _ _ _ _ _ _ h)⟩
    | _, _ => none }

end Silmaril.Logic.Lem.Directives.Linker.Examples
