module

public import Silmaril.Wasm.Wax.Full.Decompile.InlineExports.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports.Core

public section

/-! # Necessary export order in the forward compiler

Each global consumes one index, including a private global. All its inline names
share that index. Memory declarations use a separate counter. Compact imports
and guarded exports can generate standalone fields and are outside this profile.
No decompiler success, validation result, or index-space bound is assumed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.InlineExports

/-- Nondecreasing global indices in the actual resolved export section. -/
theorem resolved {p : Module Loc} {t : Target.Text.Module} {o : Target.Output}
    (hp : PlainInlineI32 p) (hl : Lower.lowerModule p = .ok t)
    (hr : Resolve.module_ {} t = .ok o) : GlobalOrder o.payload.exports :=
  Proofs.Wasm.Wax.Full.Decompile.InlineExports.resolved hp hl hr

/-- Any two global exports in section order have nondecreasing Core indices. -/
theorem compileCore {p : Module Loc} {m : Wasm.Module}
    (hp : PlainInlineI32 p) (h : RoundTrip.compileCore p = .ok m) :
    m.exports.Pairwise fun a b => ∀ i j : Wasm.GlobalIdx,
      a.index = .global i → b.index = .global j → i.toNat ≤ j.toNat :=
  Proofs.Wasm.Wax.Full.Decompile.InlineExports.compileCore hp h

end Silmaril.Wasm.Wax.Full.Decompile.InlineExports
