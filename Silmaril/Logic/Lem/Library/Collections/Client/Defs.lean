module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Shallow.Defs

/-! # Observing collection imports in a Standard Lem development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client
open Core Elaboration

/-- A decidable source-site check. It never inspects the runtime value. -/
def installs (o : Op) : Job → Bool
  | .install s ⟨_, .spec x ..⟩ p => decide (s.key x.val = o.slot.key ∧ p = o.publication)
  | _ => false

variable {t : Surface.Target} {ss : Sources} {path : Key} (d : Standard.Linked t ss)

theorem carriers : Carriers d.prepared.types := ⟨d.prepared.sets, d.prepared.maps⟩

/-- Decode a lookup using the codec selected for this file chain. -/
def read (u : Shallow.Value d.development path Op.lookup.profile.lower)
    (codec : d.prepared.results?.isSome)
    (δ : TyEnv 2) (ds : @Env 2 _ d.prepared.types δ (Op.lookup.profile.domains Ty.param))
    (k : (δ 0).carrier) (m : Map.Table (δ 0).carrier (δ 1).carrier) : Option (δ 1).carrier :=
  letI := d.prepared.types
  let e := (carriers d).table δ (.param 0) (.param 1)
  let f := Curried.uncurry δ (Op.lookup.profile.domains Ty.param) Op.lookup.profile.plain.body (u.apply δ) ds
  ((d.prepared.results?.get codec).maybeAt δ (.param 1)).symm (f k (e.symm m))

/-- Run a shallow value at the Map.union scheme. Decode its result
using the same table equivalence that encodes its arguments. -/
def merge (u : Shallow.Value d.development path Op.mapUnion.profile.lower)
    (δ : TyEnv 2) (ds : @Env 2 _ d.prepared.types δ (Op.mapUnion.profile.domains Ty.param))
    (m n : Map.Table (δ 0).carrier (δ 1).carrier) : Map.Table (δ 0).carrier (δ 1).carrier :=
  letI := d.prepared.types
  let e := (carriers d).table δ (.param 0) (.param 1)
  let f := Curried.uncurry δ (Op.mapUnion.profile.domains Ty.param) Op.mapUnion.profile.plain.body (u.apply δ) ds
  e (f (e.symm m) (e.symm n))

end Silmaril.Logic.Lem.Library.Collections.Client
