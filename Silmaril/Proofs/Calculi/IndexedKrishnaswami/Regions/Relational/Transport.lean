module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Results

public section

namespace Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational

open _root_.SSA.Indexed.MLIR.Regions
open _root_.SSA.Indexed.MLIR.Regions.Observable
open Silmaril.MLIR.Institution (Model)

theorem transports_iff {S : Vocabulary} {M N : Model S}
    (b : _root_.SSA.Indexed.MLIR.Regions.Relational.Form) (f : Maps M N) :
    b.Transports f ↔ Commutes f := by
  constructor
  · intro h n m Γ Δ u x
    exact (b.returns_blocks N u _ _).mp
      (h (b.blocks u) x (run M u x) ((b.returns_blocks M u _ _).mpr rfl))
  · intro h n m Γ Δ v x y hr
    obtain ⟨u, rfl⟩ := b.blocks.surjective v
    obtain rfl := (b.returns_blocks M u x y).mp hr
    exact (b.returns_blocks N u _ _).mpr (h u x)

end Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational
