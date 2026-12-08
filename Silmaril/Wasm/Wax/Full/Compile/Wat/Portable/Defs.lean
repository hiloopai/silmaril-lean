module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.TypeSection.Defs

@[expose] public section

/-! # Wax full lowering: the portable WAT profile (`-f wat --desugar --portable`)

The driver has three WAT outputs:
- **`-f wat`** (the default): upstream's Wax WAT, `Wat.renderModule .wax`;
- **`-f wat --desugar`**: upstream's plain WAT, `Wat.renderModule .plain`;
- **`-f wat --desugar --portable`** (opt-in): the **portable** profile, plain WAT repaired
  where upstream's text does not reassemble to the same binary under standard tools
  (`wasm-tools` 1.262).

This module is the portable profile. The first two outputs do not depend on it and are
unchanged. The repairs are the text families of the conformance inventory of the 21 `wat`
limits (F1–F6). F7, the DataCount section, is not a text repair: it stays the separate,
opt-in `wat_datacount_normalized` observation of the conformance harness.

| family | step | module |
| --- | --- | --- |
| F1 | the type section first, in binary index order | `Wat.TypeSection.hoist` |

Its expected failures are `tests/wax-full/xfail/wax-full-lean-portable.txt`.

**Failure modes beyond plain rendering:** F1 resolves the module (`Resolve.module_`). A
module that the resolver rejects, but upstream's plain printer would print, is refused
here. The binary path runs the same resolver on the same lowered module.

**What a repair claims:** each family states its own evidence. F1's reassembly claims rest
on fixtures and the corpus under the pinned `wasm-tools`, not on a proof
(`Wat.TypeSection`).
-/

namespace Silmaril.Wasm.Wax.Full.Wat.Portable

open Target Target.Text

/-- The IR-level repairs, in order (see the module doc). -/
def prepare (ro : Resolve.Options) (m : Text.Module) : Except String Text.Module :=
  TypeSection.hoist ro m

/-- The printer for a repaired module: upstream's plain printer (no printer-level repair
yet). -/
def print (m : Text.Module) : Except String String :=
  renderModule .plain m

/-- Portable WAT. -/
def render (ro : Resolve.Options) (m : Text.Module) : Except String String := do
  print (← prepare ro m)

end Silmaril.Wasm.Wax.Full.Wat.Portable
