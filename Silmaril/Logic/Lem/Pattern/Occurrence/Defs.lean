module

public import Silmaril.Logic.Lem.Pattern.Expression.Thms

/-! # Typed occurrences in the input of a Lem pattern -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern
open Core
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F}
  {n : Nat} {a b : Ty n}

/-- An address uses the introduction relation of each decomposition.
It contains neither a generated selector nor a coverage bit. -/
inductive Occurrence (F : Fragment) : Ty n → Ty n → Type
  | root {a : Ty n} : Occurrence F a a
  | child {a b c : Ty n} (s : Shape F a b) (next : Occurrence F b c) : Occurrence F a c

def Occurrence.Reads (M : Model F) (δ : TyEnv n) :
    {a b : Ty n} → Occurrence F a b → Val δ a → Val δ b → Prop
  | _, _, .root, x, y => x = y
  | _, _, .child s next, x, z => ∃ y, s.rel M δ x y ∧ next.Reads M δ y z

structure BindingAt (F : Fragment) (a : Ty n) where
  name : String
  type : Ty n
  addr : Occurrence F a type

def BindingAt.under (s : Shape F a b) (t : BindingAt F b) : BindingAt F a :=
  ⟨t.name, t.type, .child s t.addr⟩

/-- Nearest first, just like de Bruijn slots. Conjunction visits the
left pattern first, so the right binders come before the left ones. -/
def Pat.occurrences : {a : Ty n} → Pat M a → List (BindingAt F a)
  | _, .wild => []
  | a, .bind x => [⟨x, a, .root⟩]
  | _, .via v p => p.occurrences.map (BindingAt.under v.shape)
  | _, .both p q => q.occurrences ++ p.occurrences

abbrev Entry (δ : TyEnv n) := String × (Σ a, @Val n I δ a)

/-- Read actual values at their original context indices. -/
def Locals.entries (δ : TyEnv n) (l : Locals n) (ρ : Env δ l.ctx) : List (Entry (I := I) δ) :=
  List.ofFn fun i => (l[i].1, ⟨l.ctx i, ρ i⟩)

def BindingAt.Exact (M : Model F) (δ : TyEnv n) (x : Val δ a)
    (b : BindingAt F a) (e : Entry (I := I) δ) : Prop :=
  ∃ y, e = (b.name, ⟨b.type, y⟩) ∧ ∀ z, b.addr.Reads M δ x z ↔ z = y

/-- Every new slot receives the unique value at its own occurrence.
All previous values, even those with a shadowed name, survive in order. -/
def Pat.Binds (p : Pat M a) (δ : TyEnv n) (x : Val δ a) (l : Locals n)
    (ρ : Env δ l.ctx) (σ : Env δ (p.scope l).ctx) : Prop :=
  ∃ es, (p.scope l).entries δ σ = es ++ l.entries δ ρ ∧
    List.Forall₂ (BindingAt.Exact M δ x) p.occurrences es

end Silmaril.Logic.Lem.Pattern
