module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatKTree
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWat

@[expose] public section

/-! # Production WAT read-back of multi-function modules with declared locals

This is the WAT side of #9867's model `multiLowered fs`: any number of functions with direct
calls, each function with its own number of declared locals. Production
`Wat.renderModule .plain` (Wax's native printer) succeeds on it. Production `CoreWat.textCore`
(the `.core3` reader, then `parseSupported?`) reads its text as exactly `multiMod fs C`.

**Steps** (each proved in its own module under `Silmaril.Proofs.…`):
* **Layout** (`renderModule_multiLowered`). The pre-layout passes fix every field. The printer
  then returns `multiWatText fs`:
  * both type lines;
  * for each function, its head and signature lines;
  * its `(local $x_k T)` items, laid out by the printer's own `Wat.fillLines 1`, so long lists
    wrap;
  * one line per body instruction, then `)`.
* **Reader** (`sexpWatFullExec_multiWatText`). The production lexer and bracketer read that text
  as `multiDoc fs`. This holds for every chunking `fill` can choose.
* **Parse** (`parseSupported_multiDoc`). The canonical parser rejects the bare document.
  `Source.module?` then:
  * reads the two type fields;
  * reads each function field: its `(local $x_k T)` declarations, its type use `$t_0`/`$t_1`, and
    its body in the context `x_0, …, x_{nl+1}` with functions `f_0, …, f_{n-1}`;
  * assembles `multiMod fs C`.

**Premises.**
* `fs.length < 2 ^ 32`: the function index space.
* Every export name has fewer than `2 ^ 32` UTF-8 bytes: the lexer's string bound.
* Per function, `MBody fs.length f (C f)` (see `Defs`):
  * `bounded`: `2 + nl < 2 ^ 32`, the local index space;
  * `flat`: each body instruction is one flat line at depth `1`. `FlatAt.width` asks
    `2 + |line| ≤ 78`, a **sufficient** bound for the production printer's margin and not a
    necessary one;
  * `fixed`, `ne`, `hints`;
  * `read`: production `Source.expr?` reads the body as `C f` in every such context. This is
    the input's own read, with no caller fuel. `Source.expr?` runs on its internal budget.

Export names may be any strings and need not be distinct, as in `KTreesWatModule`.

**Instance: `KTree` bodies with declared locals** (`textCore_renderModule_ktreesLocals`).
`ktreesLocals fs` gives each `KTree` function its own number `nl` of declared locals.
* **Premises:**
  * `fs.length < 2 ^ 32`;
  * export names under `2 ^ 32` bytes;
  * every call below `fs.length`;
  * `2 + nl < 2 ^ 32`.
* **Discharged:** `mBody_klmfn` discharges `MBody`, through a structural cursor in the local
  context `x_0, …, x_{nl+1}`. No width premise remains, because every `KTree` line fits.
* **Result:** the read-back gives `ktreesLocalsMod fs`.
* **Zero locals:** with no declared locals this is `ktreesMod fs` (`ktreesLocalsMod_zero`) and
  the module is #9867's `kmfn` image (`ktreesLocals_zero`).

**Agreement with the resolver.**
* `readBack_resolveToCore_multiLowered` puts the read-back next to #9867's
  `resolveToCore_multiLowered`. When the bodies also have the resolver invariant
  `ResolvesBodyC` with Core code `C`, the printed WAT read back and the resolved module projected
  to Core are the same `multiMod fs C`.
* `resolveToCore_ktreesLocals` and `textCore_renderModule_ktreesLocals` are the `KTree`
  instances.

**Not claimed:**
* bodies with `block`/`if` across functions;
* production lowering `Lower.lowerModule` (`multiLowered fs` is #9867's model of its output);
* `Pipeline.compileWat`, validation, the binary/name writer and arbitrary input text.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding.Wat

/-! ## Any bodies with the interface -/

/-- **The layout**: Wax's native printer renders `multiLowered fs` as `multiWatText fs`. -/
theorem renderModule_multiLowered (fs : List (String × MFn))
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.body, FlatAt 1 ins (mWords ins))
    (hx : ∀ p ∈ fs, BodyFixed p.2.body) (hne : ∀ p ∈ fs, p.2.body ≠ []) :
    Wat.renderModule .plain (multiLowered fs) = .ok (multiWatText fs) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatLayout.renderModule_multi fs hf hx hne

/-- **The reader**: the production `.core3` lexer and bracketer read `multiWatText fs` as
`multiDoc fs`. -/
theorem sexpWatFullExec_multiWatText (fs : List (String × MFn)) (hlen : fs.length < 2 ^ 32)
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.body, FlatAt 1 ins (mWords ins))
    (hne : ∀ p ∈ fs, p.2.body ≠ []) (hl : ∀ p ∈ fs, 2 + p.2.nl < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    sexpWatFullExec? .core3 (multiWatText fs) = some (multiDoc fs) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatLex.sexpWatFullExec_multiWatText
    fs hlen hf hne hl hn

/-- **`module?`** reads the document as exactly `multiMod fs C`. -/
theorem module_multiDoc (fs : List (String × MFn)) (C : MFn → List Silmaril.Wasm.Instr)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    (Source.module? (multiDoc fs)).map Subtype.val = some (multiMod fs C) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatModule.module_multiDoc fs C hb

/-- **`parseSupported?`**: the canonical path rejects the document, and `module?` reads it. -/
theorem parseSupported_multiDoc (fs : List (String × MFn)) (C : MFn → List Silmaril.Wasm.Instr)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    parseSupported? (multiDoc fs) = some (multiMod fs C) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatModule.parseSupported_multiDoc fs C hb

/-- Production `CoreWat.textCore` reads `multiWatText fs` as exactly `multiMod fs C`. -/
theorem textCore_multiWatText (fs : List (String × MFn)) (C : MFn → List Silmaril.Wasm.Instr)
    (hlen : fs.length < 2 ^ 32) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    CoreWat.textCore (multiWatText fs) = some (multiMod fs C) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat.textCore_m fs C hlen hn hb

/-- **The read-back**: Wax's native printer succeeds on `multiLowered fs`, and production
`CoreWat.textCore` reads its text as exactly `multiMod fs C`. -/
theorem textCore_renderModule_multiLowered (fs : List (String × MFn))
    (C : MFn → List Silmaril.Wasm.Instr)
    (hlen : fs.length < 2 ^ 32) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    ∃ txt, Wat.renderModule .plain (multiLowered fs) = .ok txt ∧
      CoreWat.textCore txt = some (multiMod fs C) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat.textCore_renderModule_m fs C hlen hn hb

/-- **Agreement with the resolver**: under both body invariants, the WAT read-back and #9867's
resolution projected to Core give the same module. -/
theorem readBack_resolveToCore_multiLowered (fs : List (String × MFn))
    (R : MFn → List Target.BInstr) (C : MFn → List Silmaril.Wasm.Instr) (hlen : fs.length < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2))
    (hr : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2))
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) :
    ∃ txt, Wat.renderModule .plain (multiLowered fs) = .ok txt ∧
      resolveToCore (multiLowered fs) = .ok (multiMod fs C) ∧
      CoreWat.textCore txt = some (multiMod fs C) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat.readBack_resolve_m fs R C hlen hn hb
    hr hc

/-! ## Instance: `KTree` bodies with declared locals -/

/-- A `KTree` function with `nl` declared locals satisfies the body interface, with its code. -/
theorem mBody_klmfn (nf nl : Nat) (f : KFn) (hnf : nf ≤ 2 ^ 32)
    (hc : f.2.callsBelow nf = true) (hl : 2 + nl < 2 ^ 32) :
    MBody nf (klmfn nl f) f.2.code :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatKTree.mBody_klmfn nf nl f hnf hc hl

/-- **The `KTree` read-back with declared locals**: Wax's native printer succeeds, and
production `CoreWat.textCore` reads its text as exactly `ktreesLocalsMod fs`. -/
theorem textCore_renderModule_ktreesLocals (fs : List (String × Nat × KFn))
    (hlen : fs.length < 2 ^ 32) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.2.callsBelow fs.length = true) (hl : ∀ p ∈ fs, 2 + p.2.1 < 2 ^ 32) :
    ∃ txt, Wat.renderModule .plain (multiLowered (ktreesLocals fs)) = .ok txt ∧
      CoreWat.textCore txt = some (ktreesLocalsMod fs) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat.textCore_renderModule_kl fs hlen hn
    hc hl

/-- Production resolution of the same module, projected to Core, is `ktreesLocalsMod fs` too. -/
theorem resolveToCore_ktreesLocals (fs : List (String × Nat × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.2.callsBelow fs.length = true) (hl : ∀ p ∈ fs, 2 + p.2.1 < 2 ^ 32) :
    resolveToCore (multiLowered (ktreesLocals fs)) = .ok (ktreesLocalsMod fs) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat.resolveToCore_kl fs hlen hc hl

/-- With no declared locals the family is #9867's `kmfn` image. -/
theorem ktreesLocals_zero (fs : List (String × KFn)) :
    ktreesLocals (fs.map fun p => (p.1, 0, p.2)) = fs.map fun p => (p.1, kmfn p.2) :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat.ktreesLocals_zero fs

/-- With no declared locals the Core module is `ktreesMod`. -/
theorem ktreesLocalsMod_zero (fs : List (String × KFn)) :
    ktreesLocalsMod (fs.map fun p => (p.1, 0, p.2)) = ktreesMod fs :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat.ktreesLocalsMod_zero fs

end Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat
