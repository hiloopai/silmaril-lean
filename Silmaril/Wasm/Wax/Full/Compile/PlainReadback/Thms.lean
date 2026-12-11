module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Preservation.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Plain.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.CoreReadback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.Spelling
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.Fields
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.Pipeline

public section

/-! # Reading production plain WAT back to Core

`compileWat_iff` characterizes joint success, including the canonical fast
path. For ordinary named or abbreviated WAT, use `Fields`. This checks each
field under both contexts, including implicit type allocation, import order
and the start count. `supported` uses Core grammar functionality even if
the canonical path also succeeds. No fast-path rejection proof is required.

`matches_of_spelling` gives a sufficient route from tokens, bracket structure,
field evidence and a section comparison via the inverse bridge. Neither
`textCore`, a whole-document lexer result, nor binary decoding is a premise.
Existing lexical proofs can instead supply the `coreReading` part of `Matches`.

The scope is conditional on that comparison. A proposal-free profile alone
does not prove lexical coverage, field acceptance, agreement on type indices
or representability. Core equality excludes custom metadata and encoding
choices. Binary decoding needs `ReaderDomain`. The independent canonical
round trip needs its own output profile. No external assembler is modeled.
-/

namespace Silmaril.Wasm.Wax.Full.PlainReadback

open Silmaril Wasm Wasm.Text.Core Wasm.Binaryen.Toolkit.Wat
open Pipeline Preservation Bridge Binary.Decode Wasm.Binaryen.Toolkit.Wat.Total
open Formats.SExpEncoding Formats.SExpEncoding.Wat

/-- The production reader uses its own character and token lengths. -/
theorem reading {s : String} {ts : List Tok} {xs : List SExp} (h : Spelling s.toList ts)
    (ht : Trees ts xs) : Wat.coreReading s = some (doc xs) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.reading h ht

/-- Field evidence is necessary and sufficient for the source elaborator. -/
theorem source_iff {x : SExp} {m : Wasm.Module} :
    (Source.module? x).map Subtype.val = some m ↔ Elaborates x m :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.source_iff

/-- A field derivation suffices under either parser dispatch. -/
theorem supported {x : SExp} {m : Wasm.Module} (h : Elaborates x m) :
    parseSupported? x = some m :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.supported h

/-- The full reader also admits canonical candidates that reify to the input. -/
theorem supported_iff {x : SExp} {m : Wasm.Module} :
    parseSupported? x = some m ↔
      (parseModule? x .extended = some m ∧ moduleSyntax? m = some x) ∨ Elaborates x m :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.supported_iff

/-- Construct the payload comparison without running either document reader. -/
theorem matches_of_spelling {t : Target.Text.Module} {payload : Target.Module}
    {s : String} {ts : List Tok} {xs fs : List SExp} {first final : List FieldOut} {l : Layout}
    (hr : Wat.renderModule .plain t = .ok s) (hs : Spelling s.toList ts) (ht : Trees ts xs)
    (hf : Fields (doc xs) fs first final) (he : toTargetModule (assemble final) l = .ok payload) :
    Matches t payload :=
  ⟨s, _, fs, first, final, l, hr, reading hs ht, hf, he⟩

/-- The field criterion is exact for agreement via the source elaborator.
Canonical-only successes are handled separately by `supported_iff`. -/
theorem matches_iff {t : Target.Text.Module} {payload : Target.Module} :
    Matches t payload ↔
      ∃ s x m l, Wat.renderModule .plain t = .ok s ∧ Wat.coreReading s = some x ∧
        (Source.module? x).map Subtype.val = some m ∧ toCoreModule payload = .ok (m, l) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.matches_iff

/-- The actual rendering has the same Core module as the payload and satisfies
the independent Core 3.0 text grammar. -/
theorem readback {t : Target.Text.Module} {payload : Target.Module} (h : Matches t payload) :
    ∃ s m l, Wat.renderModule .plain t = .ok s ∧ CoreWat.textCore s = some m ∧
      Encodes s m ∧ toCoreModule payload = .ok (m, l) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.readback h

/-- Exact production acceptance through checked expansion and both WAT parser paths. -/
theorem compileWat_iff {opts : Options} {src : ByteArray} {s : String} {m : Wasm.Module} :
    Pipeline.compileWat opts .plain src = .ok s ∧ CoreWat.textCore s = some m ↔
      ∃ p t x, frontEnd opts src = .ok p ∧ openConds p = [] ∧
        Lower.lowerModule p (moduleOptions opts) = .ok t ∧ SugarExpand.check t = .ok () ∧
        Wat.renderModule .plain (SugarExpand.expand t) = .ok s ∧ Wat.coreReading s = some x ∧
        ((parseModule? x .extended = some m ∧ moduleSyntax? m = some x) ∨ Elaborates x m) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.compileWat_iff

/-- Plain output agrees with resolution without requiring validation or binary writing.
Annotations and compact imports remain separate profile components. -/
theorem compileWat_readback {opts : Options} {src : ByteArray} {p : Module Loc}
    {t : Target.Text.Module} {o : Target.Output}
    (hf : frontEnd opts src = .ok p) (hc : openConds p = [])
    (hl : Lower.lowerModule p (moduleOptions opts) = .ok t)
    (hr : Resolve.module_ (resolveOptions opts) t = .ok o) (h : Matches t o.payload) :
    ∃ s m l, Pipeline.compileWat opts .plain src = .ok s ∧ CoreWat.textCore s = some m ∧
      Encodes s m ∧ toCoreModule o.payload = .ok (m, l) ∧
      ∃ profile, Wat.plainProfile (resolveOptions opts) t = .ok profile ∧ profile.proposals = [] :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.compileWat hf hc hl hr h

/-- A successful binary run supplies the common lowering and output. Field evidence
then gives the plain rendering and the exact Core module for both readers. -/
theorem compile_readback {opts : Options} {src b : ByteArray} (hb : Pipeline.compile opts src = .ok b) :
    ∃ p t o, frontEnd opts src = .ok p ∧
      Lower.lowerModule p (moduleOptions opts) = .ok t ∧
      Resolve.module_ (resolveOptions opts) t = .ok o ∧ Binary.outputBytes o = .ok b ∧
      (Matches t o.payload → ∃ s m l, Pipeline.compileWat opts .plain src = .ok s ∧
        CoreWat.textCore s = some m ∧ Encodes s m ∧ toCoreModule o.payload = .ok (m, l) ∧
        (ReadbackGlobalsFuncsExports m → canonicalReadback? m = some m) ∧
        (ReaderDomain o → ∃ d, decodeModule b = .ok d ∧
          toCoreModule d.output.payload = .ok (m, l))) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.compile hb

open Execution.Core Numerics in
/-- At the common backend input, instantiation, startup and sequences of calls
agree for every numerical profile, host, store and list of imported addresses. -/
theorem observations {t : Target.Text.Module} {o : Target.Output} {b : ByteArray}
    (h : Matches t o.payload) (hb : Binary.outputBytes o = .ok b) (r : ReaderDomain o) :
    ∃ s m d m' l, Wat.renderModule .plain t = .ok s ∧ CoreWat.textCore s = some m ∧
      decodeModule b = .ok d ∧ toCoreModule d.output.payload = .ok (m', l) ∧ m' = m ∧
      ∀ {H : Type} (P : Numerics.Profile) (host : HostSemantics H) (st : Store H) (imports : List ExternAddr),
        (∀ c, Instantiate P host st m imports c ↔ Instantiate P host st m' imports c) ∧
        (∀ st' mi, Binaryen.Ready P host st m imports st' mi ↔
          Binaryen.Ready P host st m' imports st' mi) ∧
        ∀ calls, Binaryen.moduleObs P host st imports m calls =
          Binaryen.moduleObs P host st imports m' calls :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.observations h hb r

end Silmaril.Wasm.Wax.Full.PlainReadback
