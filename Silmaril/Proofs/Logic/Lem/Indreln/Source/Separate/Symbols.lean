module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Model

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs

open Core
open Elaboration (Entry)
variable {f : Family} {w : Elaboration.World} {s : Elaboration.Scope} {rs : List Surface.Relation} {cs : List Surface.Rule} (g : Group f w s rs cs)

theorem all_symbols (c : Entry g.fragment) : c ∈ g.symbols := by
  rcases c with ⟨_, x⟩
  unfold Group.symbols
  cases x with
  | rel j => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  | check j => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  | ctor k => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

theorem key {k c} (h : g.table.lookup k = some c) : g.key c = k := by
  have hm : (k, c) ∈ g.table := by
    obtain ⟨x, y, eq, _⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]
  obtain ⟨a, _, h⟩ := List.mem_map.mp hm
  exact (Prod.mk.inj h).2 ▸ (Prod.mk.inj h).1

theorem injective (ha : g.Advertised) : Function.Injective g.name :=
  fun x y e => List.inj_on_of_nodup_map ha.2.1 (all_symbols g x) (all_symbols g y) e

theorem lookup (ha : g.Advertised) (c : Entry g.fragment) :
    g.table.lookup (g.key c) = some c := by
  cases h : g.table.lookup (g.key c) with
  | none =>
    have hm : (g.key c, c) ∈ g.table := List.mem_map_of_mem (all_symbols g c)
    have bad := List.lookup_eq_none_iff.mp h _ hm
    simp at bad
  | some x =>
    rw [injective g ha (List.singleton_inj.mp (List.append_cancel_left (key g h)))]

end Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs
