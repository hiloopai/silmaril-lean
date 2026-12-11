module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Bodies

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
open Core Elaboration Reconstruction.Expression
variable {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    {u : Rows a s bs} {w : World} {X : Forms []} {ts : Written.Trees u w.lookup X}

private def slots : (u : Rows a s bs) → List (Slot u)
  | .matched .. => List.finRange _
  | .split .. => (List.finRange _).flatMap fun i : a.Id => List.ofFn fun c : a.G.Tag i => ⟨i, c⟩

private theorem all_slots (k : Slot u) : k ∈ slots u := by
  cases u with
  | matched => exact List.mem_finRange k
  | split =>
    obtain ⟨i, c⟩ := k
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_ofFn.mpr ⟨c, rfl⟩⟩

private theorem perm (u : Rows a s bs) :
    ((slots u).map (position u)).Perm (List.finRange bs.length) := by
  cases u with
  | matched m h =>
    change ((List.finRange _).map fun i => (m i).index).Perm _
    rwa [← List.ofFn_eq_map]
  | split post e _ h =>
    change (((List.finRange _).flatMap fun i : a.Id => List.ofFn fun c => (⟨i, c⟩ : Sigma a.G.Tag)).map
      fun k => (e k.1 k.2).index).Perm _
    simpa only [List.map_flatMap, List.map_ofFn, Function.comp_def, Equations.positions] using h

theorem bijective (u : Rows a s bs) : Function.Bijective (position u) := by
  have nodup := (perm u).nodup_iff.mpr (List.nodup_finRange bs.length)
  refine ⟨fun x y => List.inj_on_of_nodup_map nodup (all_slots x) (all_slots y), fun i => ?_⟩
  obtain ⟨k, _, e⟩ := List.mem_map.mp ((perm u).mem_iff.mpr (List.mem_finRange i))
  exact ⟨k, e⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
