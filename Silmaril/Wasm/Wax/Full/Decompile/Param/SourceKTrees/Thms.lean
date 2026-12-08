module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSourceKTrees

/-! # From `KTree` source text to the resolved, validated output

This composes landed statements of the `KTree` profile (`ktreesAst fs`, rendered as
`ktreesText fs`), applied as they are; nothing is re-proved and no source model is added.

* **`toOutput_of_same`**: every module `p` equal to `ktreesAst fs` up to locations goes through
  production `Pipeline.toOutput {}` (lowering, resolution, validation) to exactly
  `Resolve.module_ {} (ktreesLowered fs)`. Ingredients:
  - `KTreesLowerBridge.ktreesElabsTo_of_depth` and `KTreesPipeline.lowerKTrees_of_ktreesElabsTo`:
    `Lower.lowerModule p = .ok (ktreesLowered fs)`;
  - `KTreesValid.ktreesTyped_iff` and `resolve_validate_ktrees`: the lowered module resolves, and
    `Pipeline.validate` accepts the output for either custom-descriptors flag, so in particular
    for `Lower.customDescriptorsOn p {}`.
* **`toOutput_parseBytes_ktreesText`** and **`toOutput_parseString_ktreesText`**: production
  `parseBytes` (UTF-8) or `parseString` on `ktreesText fs`, then `toOutput {}`
  (`KTreesParse.parseBytes_ktreesText`/`parseString_ktreesText`).
* **`toOutput_render_ktreesAst`**: the same from `Render.render (ktreesAst fs)`.

**Premises.** Distinct export names, `callsOk fs`, and each tree's depth bounds
(`elabDepth ≤ 99999`, `depth + 2 ≤ Lower.dispatchFuel`); these are the landed lowering theorems'
own premises. There is no caller fuel premise and no validator-success premise.

**Options.** Default options only: `Pipeline.moduleOptions {} = {}` and
`Pipeline.resolveOptions {} = {}` by `rfl`, matching `Task.lowerKTrees`.

**Not claimed.** Binary encoding of the output; `KTree` bodies only (parameters, integer
literals, integer operators, two-argument calls); the source text is the renderer's own
`ktreesText`, not arbitrary Wax source.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Any module equal to the profile up to locations** lowers, resolves and validates to the
profile's resolved output. -/
theorem toOutput_of_same {fs : List (String × KFn)} (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    {p : Module Loc} (hp : SameUpToLoc p (ktreesAst fs)) :
    ∃ o, Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTrees.toOutput_of_same hnd hcalls hd hp

/-- **UTF-8 bytes of the rendered text**, parsed, lowered, resolved and validated. -/
theorem toOutput_parseBytes_ktreesText (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ p o, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let ⟨p, hp, hs⟩ := parseBytes_ktreesText fs
  let ⟨o, ho, hr⟩ := toOutput_of_same hnd hcalls hd hs
  ⟨p, o, hp, ho, hr⟩

/-- **The rendered text as a string**, parsed, lowered, resolved and validated. -/
theorem toOutput_parseString_ktreesText (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ p o, parseString (ktreesText fs) = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let ⟨p, hp, hs⟩ := parseString_ktreesText fs
  let ⟨o, ho, hr⟩ := toOutput_of_same hnd hcalls hd hs
  ⟨p, o, hp, ho, hr⟩

/-- **Render the profile AST, parse the bytes, then lower, resolve and validate.** -/
theorem toOutput_render_ktreesAst (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ txt p o, Render.render (ktreesAst fs) = .ok txt ∧ parseBytes txt.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let ⟨p, o, hp, ho, hr⟩ := toOutput_parseBytes_ktreesText fs hnd hcalls hd
  ⟨_, p, o, render_ktreesAst fs, hp, ho, hr⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees
