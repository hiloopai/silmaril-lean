module

public import Silmaril.Logic.Lem.Library.Collections.Client.Defs
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Proofs
open Core Elaboration

variable {t : Surface.Target} {ss : Sources} {path : Key} (d : Standard.Linked t ss)

theorem realized {o : Op} (has : d.development.files.jobs.any (installs o)) :
    ∃ f, d.prepared.collections o = some f ∧ Realized o f d.development.world.frame := by
  obtain ⟨j, atJob, found⟩ := List.any_eq_true.mp has
  unfold installs at found
  split at found
  · obtain ⟨hk, rfl⟩ := of_decide_eq_true found
    obtain ⟨_, f, _, supplied, value⟩ := d.collection atJob hk
    exact ⟨f, supplied, value⟩
  · cases found

theorem lookup_realized (has : d.development.files.jobs.any (installs .lookup)) :
    ∃ codec, d.prepared.results? = some codec ∧ Realized .lookup ((carriers d).lookup codec) d.development.world.frame := by
  obtain ⟨f, supplied, value⟩ := realized d has
  change d.prepared.results?.map (carriers d).lookup = some f at supplied
  obtain ⟨codec, source, rfl⟩ := Option.map_eq_some_iff.mp supplied
  exact ⟨codec, source, value⟩

theorem read_eq (u : Shallow.Value d.development path Op.lookup.profile.lower)
    (codec : d.prepared.results?.isSome)
    (has : d.development.files.jobs.any (installs .lookup)) (key : u.key = Op.lookup.slot.key)
    (δ : TyEnv 2) (ds : @Env 2 _ d.prepared.types δ (Op.lookup.profile.domains Ty.param))
    (k : (δ 0).carrier) (m : Map.Table (δ 0).carrier (δ 1).carrier) :
    read d u codec δ ds k m = m k := by
  obtain ⟨c, found, value⟩ := lookup_realized d has
  have selected : d.prepared.results?.get codec = c :=
    Option.some.inj ((Option.some_get codec).trans found)
  unfold read
  dsimp only
  erw [selected, value.shallow u key δ ds, Carriers.lookup_eq, Equiv.apply_symm_apply]

theorem merge_eq (u : Shallow.Value d.development path Op.mapUnion.profile.lower)
    (has : d.development.files.jobs.any (installs .mapUnion)) (key : u.key = Op.mapUnion.slot.key)
    (δ : TyEnv 2) (ds : @Env 2 _ d.prepared.types δ (Op.mapUnion.profile.domains Ty.param))
    (m n : Map.Table (δ 0).carrier (δ 1).carrier) :
    merge d u δ ds m n = if t == .hol then Map.prefer m n else Map.prefer n m := by
  obtain ⟨f, supplied, value⟩ := realized d has
  have eq : (carriers d).mapUnion t = f := Option.some.inj supplied
  subst f
  unfold merge
  dsimp only
  erw [value.shallow u key δ ds, Carriers.mapUnion_eq]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Proofs
