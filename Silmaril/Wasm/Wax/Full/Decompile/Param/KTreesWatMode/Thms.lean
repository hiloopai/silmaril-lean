module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatMode

/-! # Wax's default `.wax` WAT mode on the multi-function KTree profile

Production `Wat.renderModule` takes different paths in the two modes:
* `.plain` checks for `(@if …)`, then runs `SugarExpand.expandChecked`, `Resolve.declareRefs`
  and `Aliases.expand`;
* `.wax` runs only `SugarExpand.check`.

Both then assemble lines with `fieldLines mode`. The equality of the two outputs is proved in
stages; it is not assumed:
* **The `.wax` check succeeds.** `expandChecked` is `check` followed by `expand`, so this is the
  first half of the existing `expandChecked_ktreesLowered`.
* **Field lines agree.** On type and function fields, `fieldLines` does not consult the mode.
  It does so only for annotation, alias, `(@string …)` and `(@if …)` fields, and the lowered
  KTree module has none of those. So every field of `ktreesLowered fs` prints the same lines in
  both modes.
* **The renderer** (`renderModule_wax_ktreesLowered`). Both modes reduce to the same line
  assembly, the `.plain` side through the existing pre-layout fixed point. So `.wax` prints
  exactly `ktreesWatText fs`.
* **`compileWat`** (`compileWat_wax_ktreesAst`). The production `compileWat` seam is restated
  for either mode. Production `compileWat {} .wax` on the rendered profile returns
  `ktreesWatText fs`, the same string as `.plain` (`compileWat_wax_eq_plain`).

Every `.plain` result therefore carries over:
* the `CoreWat.textCore` read-back;
* the decompile round trip (`roundTrip_wax_ktrees`);
* accepted bytes → the decoded Core module (`bytes_wax_core_ktrees`).

The byte re-encoding statements of `KTreesBytesWat` are about the same text, so they apply
unchanged.

**Forward agreement at arbitrary depth.** `compileWat_ktreesText_total` pins the exact
string for either mode on `ktreesText fs` (the source printed by `render_ktreesAst`).
`compileWat_core_ktreesText_total` also identifies the result of the Core3 lexer followed
by `Wat.parseSupported?` with the successful Bridge projection of that same source.
This is structural Core equality, not an external assembler or binary identity claim.

**Premises** for the various results:
* `fs.length < 2 ^ 32`;
* distinct export names;
* `callsOk fs`;
* the older bounded signatures retain `elabDepth ≤ 99998` for compatibility;
* every export name under `2 ^ 32` UTF-8 bytes;
* the decoder premise, where bytes are the input.

There is no validation claim. Folded WAT input and other profiles are out of scope. No
production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The `.wax` renderer** prints the lowered profile as exactly `ktreesWatText fs`. -/
theorem renderModule_wax_ktreesLowered (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    Wat.renderModule .wax (ktreesLowered fs) = .ok (ktreesWatText fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.renderModule_wax_ktrees fs hlen hcalls

/-- Both production modes emit the same exact WAT, without a depth or export byte-size bound. -/
theorem compileWat_ktreesText_total (mode : Wat.Mode) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    Pipeline.compileWat {} mode (ktreesText fs).toUTF8 = .ok (ktreesWatText fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.compileWat_ktreesText_total mode fs hlen hnd
    hcalls

/-- The default front end and Bridge projection recover the profile module. -/
theorem bridgeProjection_ktreesText_total (fs : List (String × KFn))
    (hlen : fs.length ≤ 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    CoreWat.bridgeProjection (ktreesText fs) = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.bridgeProjection_ktreesText_total fs hlen hnd
    hcalls

/-- WAT read-back and the Bridge projection both succeed with the very same Core module. -/
theorem compileWat_core_ktreesText_total (mode : Wat.Mode) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    (Pipeline.compileWat {} mode (ktreesText fs).toUTF8).toOption.bind CoreWat.textCore =
      some (ktreesMod fs) ∧ CoreWat.bridgeProjection (ktreesText fs) = .ok (ktreesMod fs) := by
  rw [compileWat_ktreesText_total mode fs hlen hnd hcalls]
  exact ⟨textCore_ktreesWatText fs hlen hcalls hn,
    bridgeProjection_ktreesText_total fs (Nat.le_of_lt hlen) hnd hcalls⟩

/-- **Production `compileWat {} .wax`** on the rendered profile returns `ktreesWatText fs`. -/
theorem compileWat_wax_ktreesAst (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .wax s.toUTF8 = .ok (ktreesWatText fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.compileWat_wax_ktreesAst fs hlen hnd hcalls
    hd

/-- The two modes of production `compileWat` agree on the rendered profile. -/
theorem compileWat_wax_eq_plain (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .wax s.toUTF8 = Pipeline.compileWat {} .plain s.toUTF8 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.compileWat_wax_eq_plain fs hlen hnd hcalls
    hd

/-- The native `.wax` printer's output reads back as `ktreesMod fs`. -/
theorem textCore_renderModule_wax_ktreesLowered (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) {txt : String}
    (h : Wat.renderModule .wax (ktreesLowered fs) = .ok txt) :
    CoreWat.textCore txt = some (ktreesMod fs) := by
  rw [renderModule_wax_ktreesLowered fs hlen hcalls] at h
  cases h
  exact textCore_ktreesWatText fs hlen hcalls hn

/-- **The `.wax` round trip**: decompile, render, `compileWat {} .wax`, `textCore`. -/
theorem roundTrip_wax_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ((Convert.decompile (ktreesMod fs)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .wax s.toUTF8).toOption.bind CoreWat.textCore) =
      some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.roundTrip_wax fs hlen hnd hcalls hd hn

/-- **Accepted bytes → Wax → `.wax` WAT → the decoded Core module.** -/
theorem bytes_wax_core_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    {b : ByteArray} (hdec : Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    Convert.decompileBytes b = .ok (ktreesAst fs) ∧
      ∃ s, Render.render (ktreesAst fs) = .ok s ∧
        Pipeline.compileWat {} .wax s.toUTF8 = .ok (ktreesWatText fs) ∧
        CoreWat.textCore (ktreesWatText fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.bytes_wax_core fs hlen hnd hcalls hd hn hdec

end Silmaril.Wasm.Wax.Full.Decompile.Param
