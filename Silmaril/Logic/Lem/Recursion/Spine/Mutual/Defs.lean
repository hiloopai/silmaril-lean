module

public import Silmaril.Logic.Lem.Recursion.Spine.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Defs

/-! # Simultaneous list equations at independently selected curried arguments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual
open Core
open HigherOrder.Mutual (ctx)
variable {n k d : Nat} {F : Fragment} {a b : Ty n} {Γ : Ctx n d}

/-- Only the selected list parameter must have the same type across members. -/
abbrev Positions (S : Signature n k) (a : Ty n) := (i : Fin k) → Focus a (ctx S i)

structure Guard (F : Fragment) (a : Ty n) (Γ : Ctx n d) where
  slots : (i : Fin d) → Option (Focus a (Γ i))
  tail : Term F Γ (.list a)

def Guard.push (g : Guard F a Γ) (t : Ty n) : Guard F a (Γ.push t) :=
  ⟨Fin.cases none g.slots, Indreln.Binders.rename (Directives.Inline.shift Γ t) g.tail⟩

/-- Before reaching the decreasing argument, only agreement *at* the tail
is known. A completed expression must agree outright. -/
def Guard.Stable (g : Guard F a Γ) (u : Term F Γ b) (mode : Option (Focus a b)) : Prop :=
  ∀ (T : TypeModel), letI := T
    ∀ (M : Model F) (δ : TyEnv n) (ρ η : Env δ Γ) (xs : List (Val δ a)),
    g.tail.eval M δ ρ = xs → (∀ i, related xs (g.slots i) (ρ i) (η i)) →
    related xs mode (u.eval M δ ρ) (u.eval M δ η)

variable {S : Signature n k}

abbrev locals (S : Signature n k) (a : Ty n) := ((ctx S).push a).push (.list a)

def guard (p : Positions S a) : Guard F a (locals S a) :=
  ⟨Fin.cases none (Fin.cases none fun i => some (p i)), .var 0⟩

/-- The remaining parameters are abstracted in source order. -/
structure Branches (F : Fragment) {S : Signature n k} (p : Positions S a) where
  base : (i : Fin k) → Term F Fin.elim0 (p i).rest
  step : (i : Fin k) → Term F (locals S a) (p i).rest

namespace Branches
variable {p : Positions S a} (u : Branches F p) {T : TypeModel} (M : Model F) (δ : TyEnv n)

def Decreases : Prop := ∀ i, (guard p).Stable (u.step i) none

def row (f : Env δ (ctx S)) (i : Fin k) : List (Val δ a) → Val δ (p i).rest
  | [] => (u.base i).value M δ
  | x :: xs => (u.step i).eval M δ ((f.push x).push xs)

/-- Candidate functions are available in their original curried types. -/
def Equations (f : Env δ (ctx S)) : Prop :=
  ∀ i xs, (p i).At xs (f i) ((p i).ignore (u.row M δ f i xs))

/-- Each layer knows the answers for all members on a single suffix.
It does not cache or freeze the non-decreasing arguments. -/
def layer : List (Val δ a) → Env δ (ctx S)
  | [] => fun i => (p i).ignore ((u.base i).value M δ)
  | x :: xs => fun i => (p i).ignore (u.row M δ (layer xs) i (x :: xs))

def eval : Env δ (ctx S) := fun i => (p i).diagonal fun xs => u.layer M δ xs i

def model : Model S.fragment := S.model fun η x => u.eval M η x.1 x.2

def Valid (Y : Model S.fragment) : Prop :=
  ∀ η, u.Equations M η (fun i => Y _ (.fn i) η)

end Branches
end Silmaril.Logic.Lem.Recursion.Spine.Mutual
