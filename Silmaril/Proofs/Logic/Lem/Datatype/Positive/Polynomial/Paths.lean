module

public import Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Proofs
open Core

theorem mem_positions (t : Paths) (p : t.Index) : p ∈ t.enum := by
  induction t with
  | stop => exact p.elim
  | hole => cases p; exact List.mem_singleton_self _
  | many _ xs ih =>
    obtain ⟨j, k⟩ := p
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_map_of_mem (ih j k)⟩
  | pair _ _ l r =>
    cases p with
    | inl q => exact List.mem_append_left _ (List.mem_map_of_mem (l q))
    | inr q => exact List.mem_append_right _ (List.mem_map_of_mem (r q))

private theorem sigma_nodup {k : Nat} {B : Fin k → Type} (xs : ∀ j, List (B j))
    (ok : ∀ j, (xs j).Nodup) :
    ((List.finRange k).flatMap fun j => (xs j).map (Sigma.mk j)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, (List.nodup_finRange k).imp ?_⟩
  · exact (ok i).map fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
  · intro i j ne t h g
    obtain ⟨x, _, e⟩ := List.mem_map.mp h
    obtain ⟨y, _, f⟩ := List.mem_map.mp g
    exact ne (Sigma.mk.inj (e.trans f.symm)).1

theorem positions_nodup (t : Paths) : (t.enum).Nodup := by
  induction t with
  | stop => exact List.nodup_nil
  | hole => exact List.nodup_singleton _
  | many _ xs ih => exact sigma_nodup _ ih
  | pair _ _ l r =>
    refine List.nodup_append.mpr ⟨l.map Sum.inl_injective, r.map Sum.inr_injective, ?_⟩
    rintro _ h _ g eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp g
    cases eq

theorem empty_complete {n k} (t : Template n k) (x : (code t).Applied Empty) : (empty? t).isSome := by
  induction t with
  | param | arr | named => exact (x.2 ()).elim
  | bool | nat | list => rfl
  | prod a b l r =>
    obtain ⟨u, v⟩ := ((code a).pairEquiv (code b)).symm x
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.mp (l u)
    obtain ⟨_, f⟩ := Option.isSome_iff_exists.mp (r v)
    simp [empty?, e, f]; rfl

end Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Proofs
