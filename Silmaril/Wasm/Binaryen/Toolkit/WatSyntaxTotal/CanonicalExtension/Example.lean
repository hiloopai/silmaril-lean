module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Defs

/-! # The extended canonical policy on indirect calls: executable pins

A table-free module whose functions use `call_indirect 0 (type 0)` and
`return_call_indirect 0 (type 0)`. Its canonical tree is rejected by the legacy policy and
accepted by `CanonicalPolicy.extended`, which returns exactly the module. `parseSupported?`
(extended policy) reads it through the canonical path; `legacySupported?` (the former production
composition) needs the fallback; both give the module. These are
executable `#guard`s, not kernel proofs: the canonical parser reads numerals with core
`String.toNat?`, which the kernel does not reduce. The read-back theorem for this fragment is a
separate step. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.CanonicalExtensionExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def i32T : ValType := .num (.int .i32)

abbrev ty0 : TypeIdx := ⟨⟨0, by decide⟩⟩

def module : Wasm.Module :=
  { types := [⟨[⟨true, [], .func { params := [i32T], results := [i32T] }⟩]⟩],
    funcs :=
      [⟨ty0, [], [.intConst .i32 7, .localGet ⟨⟨0, by decide⟩⟩,
        .callIndirect ⟨⟨0, by decide⟩⟩ ty0]⟩,
       ⟨ty0, [], [.intConst .i32 7, .localGet ⟨⟨0, by decide⟩⟩,
        .returnCallIndirect ⟨⟨0, by decide⟩⟩ ty0]⟩] }

/- Executable pins. -/
#guard ((moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument?) ==
  some ("(module (type (func (param i32) (result i32))) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 call_indirect 0 (type 0)) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 return_call_indirect 0 (type 0)))")
-- The legacy policy rejects the canonical tree; the extended policy reads it back exactly.
#guard ((moduleSyntax? module).bind (fun x => parseCanonical? x)).isNone
#guard ((moduleSyntax? module).bind (parseCanonicalWith? .extended)).bind moduleSyntax? ==
  moduleSyntax? module
-- `parseSupported?` (canonical) and `legacySupported?` (fallback) agree on the result.
#guard ((moduleSyntax? module).bind parseSupported?).bind moduleSyntax? == moduleSyntax? module
#guard ((moduleSyntax? module).bind legacySupported?).bind moduleSyntax? ==
  moduleSyntax? module

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.CanonicalExtensionExample
