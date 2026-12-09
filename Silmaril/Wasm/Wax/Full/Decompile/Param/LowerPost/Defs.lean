module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerSecond.Defs

@[expose] public section

/-! # The driver's continuation after the field passes, on the constant template

`postPassOf remap st` is the tail of `Lower.lowerModuleAll` after its second `lowerFields`
pass, written for the constant template: no inline signatures, no conditional field, no feature
annotation, run `0`. It is the production code (the `rec`-sentinel check, `synthesizedFields`,
`reorderGuarded`, the provenance and its completeness) with those values substituted, and the
equation `lowerModuleAll_constAst_passes` (`LowerPost/Thms.lean`) checks it against the
production definition by unfolding.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower

/-- The post-pass continuation of `lowerModuleAll` on the constant template. -/
def postPassOf (remap : String → String) (st : FieldState) :
    Except String (Target.Text.Module × List Pipeline.Provenance.Piece × Bool × List FieldForm ×
      List AliasForm) := do
  let out := st.out
  if let some n := (out.flatMap fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs).find?
      (·.startsWith "<rec-reuse:") then
    throw s!"not lowered yet: a function's synthesized type would reuse `{((n.drop 11).dropEnd 1).toString}`, a member of a rec group; upstream reuses it and rejects the module (module lane)"
  let synth := synthesizedFields remap [] out (declare := !false)
  let out := out ++ synth
  let feats : List Target.Text.ModuleField := []
  let prov := feats.map (fun _ => Pipeline.Provenance.Piece.leaf 0) ++ st.prov ++
    synth.map (fun _ => Pipeline.Provenance.Piece.leaf 0)
  return ({ name := st.name, fields := feats ++ reorderGuarded out }, prov,
    !reorderGuardedNeeded out && st.provComplete && prov.length == feats.length + out.length,
    st.formBatches.reverse.flatten, st.aliasBatches.reverse.flatten)

end Silmaril.Wasm.Wax.Full.Decompile.Param
