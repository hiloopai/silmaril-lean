module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Defs
public import Silmaril.Logic.Lem.Library.Collections.Map.Defs

/-! # Collection operations uniform in the carrier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections
open Core

/-- Fill missing interpretations without overriding an executable value.
Lookup is reserved for the prepared Maybe codec even when it is absent. -/
def Supply.supplement {D : TypeModel} (base extra : Supply D) : Supply D := fun o =>
  if o = .lookup then base o else base o <|> extra o

structure Carriers (D : TypeModel) : Prop where
  sets : Sugar.Sets.Realizes D
  maps : Maps D

namespace Carriers
variable {D : TypeModel} (h : Carriers D) {n : Nat} (δ : TyEnv n) (x y : Ty n)

def pred : Val δ (set x) ≃ (Val δ x → Bool) :=
  Equiv.cast (Sugar.Sets.carrier h.sets δ x)

def table : Val δ (mapTy x y) ≃ Map.Table (Val δ x) (Val δ y) :=
  Equiv.cast (h.maps.carrier δ x y)

local notation "a" => Ty.param 0
local notation "b" => Ty.param 1
local notation "c" => Ty.param 2

def lookup (r : Indreln.Source.Adapter.Results D) : Op.lookup.Value D :=
  fun (δ : TyEnv 2) k m => r.maybeAt δ b (h.table δ a b m k)

def mapUnion (t : Surface.Target) : Op.mapUnion.Value D := fun (δ : TyEnv 2) m n =>
  let e := h.table δ a b
  e.symm (if t == .hol then Map.prefer (e m) (e n) else Map.prefer (e n) (e m))

/-- These operations require neither carrier enumeration nor equality tests.
Lookup additionally requires a representation for the optional result. -/
def executable (t : Surface.Target) (r : Option (Indreln.Source.Adapter.Results D)) : Supply D
  | .empty => some fun (δ : TyEnv 1) => (h.pred δ a).symm (fun _ => false)
  | .universal => some fun (δ : TyEnv 1) => (h.pred δ a).symm (fun _ => true)
  | .member => some fun (δ : TyEnv 1) x s => h.pred δ a s x
  | .union => some fun (δ : TyEnv 1) s u => (h.pred δ a).symm (fun x => h.pred δ a s x || h.pred δ a u x)
  | .diff => some fun (δ : TyEnv 1) s u => (h.pred δ a).symm (fun x => h.pred δ a s x && !h.pred δ a u x)
  | .inter => some fun (δ : TyEnv 1) s u => (h.pred δ a).symm (fun x => h.pred δ a s x && h.pred δ a u x)
  | .mapEmpty => some fun (δ : TyEnv 2) => (h.table δ a b).symm Map.empty
  | .mapUnion => some (h.mapUnion t)
  | .domain => some fun (δ : TyEnv 2) m => (h.pred δ a).symm (fun k => (h.table δ a b m k).isSome)
  | .map => some fun (δ : TyEnv 3) f m => (h.table δ a c).symm (Map.image (fun _ => f) (h.table δ a b m))
  | .mapi => some fun (δ : TyEnv 3) f m => (h.table δ a c).symm (Map.image f (h.table δ a b m))
  | .lookup => r.map h.lookup
  | _ => none

end Carriers
end Silmaril.Logic.Lem.Library.Collections
