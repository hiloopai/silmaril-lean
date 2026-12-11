module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs

/-! # Universally quantified equations with explicit type parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified
open Core

abbrev every : Scheme := ⟨1, .arr (.arr (.param 0) .bool) .bool⟩
abbrev equal : Scheme := ⟨1, .arr (.param 0) (.arr (.param 0) .bool)⟩

structure Operators (F : Fragment) where
  all : F.Const every
  eq : F.Const equal

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d}

inductive Law (F : Fragment) {n : Nat} : {d : Nat} → Ctx n d → Type
  | eq {d : Nat} {Γ : Ctx n d} {a : Ty n} (l r : Term F Γ a) : Law F Γ
  | all {d : Nat} {Γ : Ctx n d} (a : Ty n) (p : Law F (Γ.push a)) : Law F Γ

abbrev Closed (F : Fragment) (n : Nat) := Law F (Fin.elim0 : Ctx n 0)

def Law.term (L : Operators F) : {d : Nat} → {Γ : Ctx n d} → Law F Γ → Term F Γ .bool
  | _, _, .eq (a := a) l r => .app (.app (.global ⟨_, L.eq, fun _ => a⟩) l) r
  | _, _, .all a p => .app (.global ⟨_, L.all, fun _ => a⟩) (.lam (p.term L))

def encode (key : Ref F n → Elaboration.Key) (e : Core.Linked F n 0) : Fields :=
  ["params", toString n, "bool"] ++ bodyFieldsAt key e

def Law.fields (L : Operators F) (key : Ref F n → Elaboration.Key) (p : Closed F n) : Fields :=
  encode key (p.term L).erase

variable {D : TypeModel}

def Law.holds (M : Model F) (δ : TyEnv n) :
    {d : Nat} → {Γ : Ctx n d} → Law F Γ → Env δ Γ → Prop
  | _, _, .eq l r, ρ => l.eval M δ ρ = r.eval M δ ρ
  | _, _, .all a p, ρ => ∀ x : Val δ a, p.holds M δ (ρ.push x)

/-- Logical values are required only at the types where they occur. -/
def Law.logical (L : Operators F) (M : Model F) (δ : TyEnv n) :
    {d : Nat} → {Γ : Ctx n d} → Law F Γ → Prop
  | _, _, .eq (a := a) .. => ∀ x y : Val δ a,
      (Ref.eval M δ ⟨_, L.eq, fun _ => a⟩) x y = true ↔ x = y
  | _, _, .all a p => (∀ f : Val δ a → Bool,
      (Ref.eval M δ ⟨_, L.all, fun _ => a⟩) f = true ↔ ∀ x, f x = true) ∧ p.logical L M δ

/-- A second interpretation need only agree under the actual substitutions
in the term, even when one symbol occurs at several different types. -/
def Same {a : Ty n} (M K : Model F) (δ : TyEnv n) (t : Term F Γ a) : Prop :=
  ∀ r ∈ Lem.ToHOL.refs t, r.eval M δ = r.eval K δ

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified
