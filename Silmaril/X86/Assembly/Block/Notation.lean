module

public import Silmaril.X86.Assembly.Block.Defs
public meta import Silmaril.X86.Assembly.Block.Defs
public import Silmaril.X86.Assembly.Body.Notation

/-!
# `x86block%`: notation for annotated assembly blocks

`x86block%` extends `x86body%` with an annotation layer.  The body text is
still validated by the existing checked-literal machinery (parse, profile-check,
encode/decode round-trip from #6661); the annotation is then checked by
`checkAnnotations`, which calls `decide +kernel`.

An elaboration-time error is raised if either check fails; there is no way to
construct an `AssemblyBlock` with invalid annotations.

## Syntax

```lean
x86block% (kind := .sysvFunction)
    "mov eax, edi\nxor ecx, ecx\nret"
    (vars := { inputs := [⟨"arg0", .rdi, .w64⟩], outputs := [⟨"ret", .rax, .w32⟩] })
    (clobbers := { actualClobbers := [.rcx], mayClobber := [.rcx],
                   preserved      := Silmaril.X86.sysv64.calleeSaved,
                   flags := { carry := .cleared, overflow := .cleared,
                              zero := .defined, sign := .cleared,
                              parity := .defined, adjust := .undefined } })
```

The macro expands to:

```lean
{ literal  := x86body% "..."
  kind     := .sysvFunction
  vars     := { ... }
  clobbers := { ... }
  valid    := by decide +kernel } : AssemblyBlock "..."
```

## Composing with existing literals

```lean
let lit := x86body% "mov eax, edi\nret"
let block := AssemblyBlock.ofLiteral lit .sysvFunction myVars myClobbers (by decide +kernel)
```
-/

public meta section

namespace Silmaril.X86.Assembly.Block

open Lean
open Silmaril.X86.Assembly.Body (validate)

/-- Elaborate an `AssemblyBlock` from explicit kind, vars and clobbers terms.
The body text is first validated by `validate` (the same check `x86body%` uses),
and the annotation is checked by `decide +kernel`. -/
macro "x86block% " kind:term " " source:str " " vars:term " " clobbers:term : term => do
  match validate source.getString with
  | .error message => Macro.throwErrorAt source s!"x86 block: body error: {message}"
  | .ok () =>
    `(term| ({
        literal  := x86body% $source
        kind     := $kind
        vars     := $vars
        clobbers := $clobbers
        valid    := by
          show checkAnnotations (x86body% $source).instructions $kind $vars $clobbers = []
          decide +kernel
      } : AssemblyBlock $source))

end Silmaril.X86.Assembly.Block
