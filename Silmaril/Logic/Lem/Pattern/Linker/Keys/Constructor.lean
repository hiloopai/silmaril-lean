module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Recover a constructor's source arguments from its grouped result -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys
open Core (Ty)
open Elaboration
variable {n : Nat}

/-- Consume exactly one arrow per written parameter or constructor
argument. A product-valued domain keeps its own grouping. -/
def arrows {n : Nat} : Nat → Ty n → Option (List (Ty n) × Ty n)
  | 0, b => some ([], b)
  | k+1, .arr a b => (arrows k b).map fun (xs, r) => (a :: xs, r)
  | _, _ => none

/-- The canonical constructor and its installed scheme agree on one
specialization at every occurrence of each type parameter. -/
def Domains (w : World) (ns : Namespace) (p : Surface.Path) (out : Ty n)
    (ds : List (Ty n)) : Prop :=
  ∃ k entry f, ns.constructorAt (components p) = some k ∧ w.lookup k = some entry ∧
    Shape.originalScheme ns k entry.1 = some f ∧ ∃ τ : Fin entry.1.arity → Ty n,
      (∀ i, TupleShape.Valid (τ i)) ∧ f.val.subst τ = ds.foldr Ty.arr out

/-- Read the scheme backwards. All parameters must be visible in the
result. Recheck the entire curried type in the language of source keys. -/
def domains (w : World) (ns : Namespace) (p : Surface.Path) (out : Ty n) (count : Nat) :
    Option {ds // ds.length = count ∧ Domains w ns p out ds} :=
  match hk : ns.constructorAt (components p) with
  | none => none
  | some k =>
    match he : w.lookup k with
    | none => none
    | some entry =>
      match hf : Shape.originalScheme ns k entry.1 with
      | none => none
      | some f => do
        let (ds, b) ← arrows count f.val
        let τ ← (arguments ⟨entry.1.arity, b⟩ out p.root.span).toOption
        let ts := ds.map (Ty.subst τ.val)
        if ok : ts.length = count ∧
            (∀ i, TupleShape.Valid (τ.val i)) ∧ f.val.subst τ.val = ts.foldr Ty.arr out then
          return ⟨ts, ok.1, k, entry, f, hk, he, hf, τ.val, ok.2⟩
        else none

end Silmaril.Logic.Lem.Pattern.Linker.Keys
