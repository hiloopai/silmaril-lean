module

public import Silmaril.Logic.Lem.Datatype.Model.Defs

/-! # Induction predicates and structural folds through lists and products -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype
open Core

variable {H : Header} {I : TypeModel} (ν : Sizes H.lengths) (δ : TyEnv H.params)

namespace Field

/-- Lift a simultaneous predicate to all recursive positions in a field. -/
def All (P : (i : H.Index) → Val δ (H.self ν i) → Prop) :
    (s : Field H) → Val δ (s.type ν) → Prop
  | .atom _, _ => True
  | .member i, x => P i x
  | .prod a b, xy => All P a xy.1 ∧ All P b xy.2
  | .list a, xs => ∀ x ∈ (show List _ from xs), All P a x

/-- Each sort may have its own result type. Nonrecursive data stay unchanged. -/
def Result (V : H.Atom → Type) (R : H.Index → Type) : Field H → Type
  | .atom a => V a
  | .member i => R i
  | .prod a b => Result V R a × Result V R b
  | .list a => List (Result V R a)

def mapChildren {R : H.Index → Type} (f : (i : H.Index) → Val δ (H.self ν i) → R i) :
    (s : Field H) → Val δ (s.type ν) → Result (H.values I ν δ) R s
  | .atom _, x => x
  | .member i, x => f i x
  | .prod a b, xy => (mapChildren f a xy.1, mapChildren f b xy.2)
  | .list a, xs => List.map (mapChildren f a) xs

end Field

namespace Group
variable {G : Group H} {V : H.Atom → Type} {R : H.Index → Type}

abbrev Algebra (G : Group H) (V : H.Atom → Type) (R : H.Index → Type) :=
  (i : H.Index) → (c : G.Tag i) → ((j : G.Slot i c) → (G.field i c j).Result V R) → R i

def Tree.fold (b : G.Algebra V R) : {s : Field H} → G.Tree V s → s.Result V R
  | _, .atom _ x => x
  | _, .node i c xs => b i c (fun j => (xs j).fold b)
  | _, .pair x y => (x.fold b, y.fold b)
  | _, .many _ xs => List.ofFn fun j => (xs j).fold b

def Realizes.fold (h : G.Realizes I) (b : G.Algebra (H.values I ν δ) R)
    (i : H.Index) (x : Val δ (H.self ν i)) : R i :=
  ((h.fieldEquiv ν δ (.member i)).symm x).fold b

end Group
end Silmaril.Logic.Lem.Datatype
