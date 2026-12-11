module

public import Silmaril.Logic.Lem.Elaboration.World.Defs

/-! # Frame of an interpreted recursive declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source
open Core Elaboration

/-- The designated table and names determine the full output frame,
independently of the executable checker and the abstract model. -/
def batch (v : Frame) {F : Fragment} (names : Key → Option (Entry F)) (N : @Model v.types F) : Frame :=
  let w : World := {
    frag := v.frag, data := v.data, lists := v.lists, lookup := v.lookup
    types := v.types, runtime := v.runtime, bodyAt := v.bodyAt, families := v.families
    model := fun [_] ty _ δ => (ty.body.denote δ).point }
  { (w.batch names N (fun [_] ty _ δ => (ty.body.denote δ).point)).frame with Note := v.Note, notes := v.notes }

end Silmaril.Logic.Lem.Recursion.Source
