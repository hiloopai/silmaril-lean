module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs

@[expose] public section

/-! # What a plain rendering requires of a reader

A plain rendering (`Mode.plain`) contains no Wax-only syntax. It is not, in general,
WebAssembly 3.0 Core WAT: it uses the text syntax of every proposal the module uses.
`plainProfile` computes those requirements for one module:

* `proposals`: the post-3.0 proposals of the resolved payload (`Target.Module.proposals`):
  threads, stack switching, wide arithmetic, custom descriptors, custom page sizes, legacy
  exceptions. Each brings its own text syntax, such as `shared`, `cont`, `resume`,
  `i64.add128`, `(exact …)`, `descriptor`, `(pagesize n)` and `try … catch`.
* `compactImportSyntax`: the module writes `(import "m" (item …) …)` groups, the text
  syntax of the compact-import-section proposal.
* `annotations`: the `(@metadata.code.…)` annotations present. A Core 3.0 reader treats
  every annotation as whitespace (`Formats.SExpEncoding.Wat`, and the image tests of
  `Wat.ModuleTests`): it reads the same module without the hints. A reader that
  implements a hint proposal reads that annotation into a custom section. `wasm-tools`
  1.262.0 reads `branch_hint` and ignores `instr_freq`, `call_targets` and
  `compilation_priority`.

A module whose profile is empty in all three is plain Core 3.0 WAT.
-/

namespace Silmaril.Wasm.Wax.Full.Wat

open Target Target.Text

structure PlainProfile where
  proposals : List Proposal
  compactImportSyntax : Bool
  annotations : List String
  deriving Repr, DecidableEq, Inhabited

def PlainProfile.isCore (p : PlainProfile) : Bool :=
  p.proposals.isEmpty && !p.compactImportSyntax && p.annotations.isEmpty

/-- The annotation names a function's hints and priority print. -/
def hintNames (h : Hints TIdx) : List String :=
  (if h.branch.isSome then ["metadata.code.branch_hint"] else []) ++
  (if h.freq.isSome then ["metadata.code.instr_freq"] else []) ++
  (if h.targets.isSome then ["metadata.code.call_targets"] else [])

def annotationNames (m : Target.Text.Module) : List String :=
  let fromField : ModuleField → List String
    | .func _ _ _ body _ prio =>
      ((preorderList body).flatMap fun | .hinted h _ => hintNames h | _ => []) ++
      (if prio.isSome then ["metadata.code.compilation_priority"] else [])
    | _ => []
  (m.fields.flatMap fromField).eraseDups

/-- The reader requirements of a module's plain rendering. -/
def plainProfile (opts : Resolve.Options) (m : Target.Text.Module) : Except String PlainProfile := do
  let o ← Resolve.module_ opts m
  pure { proposals := o.payload.proposals.eraseDups
         compactImportSyntax := m.fields.any fun
           | .importGroup1 .. | .importGroup2 .. => true | _ => false
         annotations := annotationNames m }

end Silmaril.Wasm.Wax.Full.Wat
