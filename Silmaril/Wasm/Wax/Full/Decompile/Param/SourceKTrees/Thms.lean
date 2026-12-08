module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSourceKTrees

/-! # From `KTree` source text to the resolved, validated output

`toOutput_of_same_total` applies to any module equal to `ktreesAst fs` up to locations.
Distinct export names and `callsOk fs = true` suffice at any expression depth.
`ktreesElabsTo_of_callsOk` and `lowerKTrees_of_ktreesElabsTo_total` give production
lowering. `ktreesTyped_iff` and `resolve_validate_ktrees` give resolution and validation
for the custom-descriptors flag selected by the pipeline.

The three source corollaries use the renderer's `ktreesText fs` as UTF-8 bytes or a string,
or start with `Render.render (ktreesAst fs)`. All use default options and identify the
pipeline output with the result of `Resolve.module_ {} (ktreesLowered fs)`.
The original statements retain their `hd` argument for compatibility.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Any module equal to the profile up to locations** lowers, resolves and validates to the
profile's resolved output. -/
theorem toOutput_of_same_total {fs : List (String × KFn)} (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true)
    {p : Module Loc} (hp : SameUpToLoc p (ktreesAst fs)) :
    ∃ o, Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTrees.toOutput_of_same_total hnd hcalls hp

/-- **UTF-8 bytes of the rendered text**, parsed, lowered, resolved and validated. -/
theorem toOutput_parseBytes_ktreesText_total (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    ∃ p o, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let ⟨p, hp, hs⟩ := parseBytes_ktreesText fs
  let ⟨o, ho, hr⟩ := toOutput_of_same_total hnd hcalls hs
  ⟨p, o, hp, ho, hr⟩

/-- **The rendered text as a string**, parsed, lowered, resolved and validated. -/
theorem toOutput_parseString_ktreesText_total (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    ∃ p o, parseString (ktreesText fs) = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let ⟨p, hp, hs⟩ := parseString_ktreesText fs
  let ⟨o, ho, hr⟩ := toOutput_of_same_total hnd hcalls hs
  ⟨p, o, hp, ho, hr⟩

/-- **Render the profile AST, parse the bytes, then lower, resolve and validate.** -/
theorem toOutput_render_ktreesAst_total (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    ∃ txt p o, Render.render (ktreesAst fs) = .ok txt ∧ parseBytes txt.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let ⟨p, o, hp, ho, hr⟩ := toOutput_parseBytes_ktreesText_total fs hnd hcalls
  ⟨_, p, o, render_ktreesAst fs, hp, ho, hr⟩

/-! ## Compatibility with the bounded statements -/

/-- Bounded form of `toOutput_of_same_total`. -/
theorem toOutput_of_same {fs : List (String × KFn)} (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    {p : Module Loc} (hp : SameUpToLoc p (ktreesAst fs)) :
    ∃ o, Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTrees.toOutput_of_same hnd hcalls hd hp

/-- Bounded form of `toOutput_parseBytes_ktreesText_total`. -/
theorem toOutput_parseBytes_ktreesText (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ p o, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let _ := hd
  toOutput_parseBytes_ktreesText_total fs hnd hcalls

/-- Bounded form of `toOutput_parseString_ktreesText_total`. -/
theorem toOutput_parseString_ktreesText (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ p o, parseString (ktreesText fs) = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let _ := hd
  toOutput_parseString_ktreesText_total fs hnd hcalls

/-- Bounded form of `toOutput_render_ktreesAst_total`. -/
theorem toOutput_render_ktreesAst (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ txt p o, Render.render (ktreesAst fs) = .ok txt ∧ parseBytes txt.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let _ := hd
  toOutput_render_ktreesAst_total fs hnd hcalls

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees
