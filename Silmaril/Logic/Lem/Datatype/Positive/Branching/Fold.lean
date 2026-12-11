module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model

/-! # Recursion over every input of a positive arrow -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core
variable {H : Header} {G : Group H} {D : TypeModel} {ν : Sizes H.lengths} {δ : TyEnv H.params}

namespace Code
def All (P : (i : H.Index) → Val δ (H.self ν i) → Prop) :
    {s : Field H} → (a : Code s) → Val δ (a.type ν) → Prop
  | _, .atom _, _ => True
  | _, .member i, x => P i x
  | _, .prod a b, xy => All P a xy.1 ∧ All P b xy.2
  | _, .list a, xs => ∀ x ∈ (show List _ from xs), All P a x
  | _, .power _ a, f => ∀ x, All P a (f x)

def Result (V : H.Atom → Type) (R : H.Index → Type) : {s : Field H} → Code s → Type
  | _, .atom a => V a
  | _, .member i => R i
  | _, .prod a b => Result V R a × Result V R b
  | _, .list a => List (Result V R a)
  | _, .power d a => V d → Result V R a

def mapChildren {R : H.Index → Type} (f : (i : H.Index) → Val δ (H.self ν i) → R i) :
    {s : Field H} → (a : Code s) → Val δ (a.type ν) → a.Result (H.values D ν δ) R
  | _, .atom _, x => x
  | _, .member i, x => f i x
  | _, .prod a b, xy => (mapChildren f a xy.1, mapChildren f b xy.2)
  | _, .list a, xs => List.map (mapChildren f a) xs
  | _, .power _ a, g => fun x => mapChildren f a (g x)
end Code

abbrev Labels.Algebra (L : Labels G) (V : H.Atom → Type) (R : H.Index → Type) :=
  (i : H.Index) → (c : G.Tag i) → ((j : G.Slot i c) → (L.slot i c j).Result V R) → R i

variable {L : Labels G} {V : H.Atom → Type} {R : H.Index → Type}

def Tree.fold (b : L.Algebra V R) : {s : Field H} → {a : Code s} → Tree L V a → a.Result V R
  | _, _, .atom _ x => x
  | _, _, .node i c xs => b i c fun j => fold b (xs j)
  | _, _, .pair x y => (fold b x, fold b y)
  | _, _, .many _ xs => List.ofFn fun j => fold b (xs j)
  | _, _, .power _ xs => fun x => fold b (xs x)

def Labels.Realizes.fold (h : L.Realizes D) (b : L.Algebra (H.values D ν δ) R)
    (i : H.Index) (x : Val δ (H.self ν i)) : R i :=
  Tree.fold b ((h.fieldEquiv ν δ (.member i)).symm x)

end Silmaril.Logic.Lem.Datatype.Positive.Branching
