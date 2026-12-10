module

public import Silmaril.Logic.Lem.Library.Collections.Client.Defs
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client

/-! # Recovering selected collection meanings after all imports -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client
open Core Elaboration

variable {t : Surface.Target} {ss : Sources} {path : Key} (d : Standard.Linked t ss)

theorem realized {o : Op} (has : d.development.files.jobs.any (installs o)) :
    ∃ f, d.prepared.collections o = some f ∧ Realized o f d.development.world.frame :=
  Proofs.realized d has

theorem lookup_realized (has : d.development.files.jobs.any (installs .lookup)) :
    ∃ codec, d.prepared.results? = some codec ∧ Realized .lookup ((carriers d).lookup codec) d.development.world.frame :=
  Proofs.lookup_realized d has

theorem hasCodec (has : d.development.files.jobs.any (installs .lookup)) :
    d.prepared.results?.isSome :=
  let ⟨_, found, _⟩ := lookup_realized d has
  by rw [found]; rfl

theorem read_eq (u : Shallow.Value d.development path Op.lookup.profile.lower)
    (codec : d.prepared.results?.isSome)
    (has : d.development.files.jobs.any (installs .lookup)) (key : u.key = Op.lookup.slot.key)
    (δ : TyEnv 2) (ds : @Env 2 _ d.prepared.types δ (Op.lookup.profile.domains Ty.param))
    (k : (δ 0).carrier) (m : Map.Table (δ 0).carrier (δ 1).carrier) :
    read d u codec δ ds k m = m k :=
  Proofs.read_eq d u codec has key δ ds k m

theorem merge_eq (u : Shallow.Value d.development path Op.mapUnion.profile.lower)
    (has : d.development.files.jobs.any (installs .mapUnion)) (key : u.key = Op.mapUnion.slot.key)
    (δ : TyEnv 2) (ds : @Env 2 _ d.prepared.types δ (Op.mapUnion.profile.domains Ty.param))
    (m n : Map.Table (δ 0).carrier (δ 1).carrier) :
    merge d u δ ds m n = if t == .hol then Map.prefer m n else Map.prefer n m :=
  Proofs.merge_eq d u has key δ ds m n

end Silmaril.Logic.Lem.Library.Collections.Client
