module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Index
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Source
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Resolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Bytes

public section

/-! # Inline exports on i32 globals following a plain memory section

The two independent lists contain memory32 or memory64 declarations and mutable or
immutable i32 constant globals. There are no imports, functions or other definitions.
Each global can be private or have one arbitrary string as its export name.
Private globals consume an index. Export names occur in global declaration order.
The bound on global count prevents wrapping in the decompiler's 32-bit indices. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations

variable (ms : List Wasm.MemoryType) (slots : List Slot)

/-- Export names retain declaration order, including when numbering starts at an offset. -/
theorem exportNames (k : Nat) :
    (exportList slots k).map Wasm.Export.name = names slots :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportNames slots k

/-- Filtering the section at a global's actual index recovers exactly its optional export. -/
theorem exportLookup (k : Nat) (hcap : k + slots.length ≤ 2^32)
    (x : Slot × Nat) (hx : x ∈ slots.zipIdx k) :
    (exportList slots k).filter (fun e => e.index == .global ⟨Convert.idx x.2⟩) = atIndex x :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportLookup slots k hcap x hx

/-- The production field traversal reproduces the complete ordered export section. -/
theorem ordered (hcap : slots.length ≤ 2^32) :
    Convert.loweredExports (exportCore ms slots) 0 0 = exportList slots :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.ordered ms slots hcap

/-- Production validation checks memory validity and uniqueness of exported names. -/
theorem exportValidates_iff :
    (Validation.validate? (exportCore ms slots)).isSome ↔
      (∀ mt ∈ ms, mt.Valid) ∧ (names slots).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportValidates_iff ms slots

/-- The exact fields include each generated identifier and the matching inline attributes. -/
theorem exportFields (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) : Fields (exportCore ms slots) (exportAst ms slots) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportFields ms slots hv hn hcap

/-- Every emitted field has a renderer, lexer and parser contract, even for escaped names. -/
theorem exportReadable : Readable (exportAst ms slots) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportReadable ms slots

/-- Both production source entry points yield the same located module.
Erasing locations recovers the exact decompiled fields. -/
theorem exportSource (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) :
    let m := exportCore ms slots
    let d := exportAst ms slots
    Convert.decompile m = .ok d ∧ ∃ s p, Render.render d = .ok s ∧
      parseString s = .ok p ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = d ∧ RoundTrip.sourcePrefix m = .ok p :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportSource ms slots hv hn hcap

/-- Both field passes can resume on an arbitrary suffix. The state records every global,
including private ones, with its path, symbolic field and provenance in declaration order. -/
theorem lowerExportPrefix (ss : List ExportSite) (tail : Module Loc) (st : Lower.FieldState)
    (C : Lower.FieldCtx) (fr : List (String × String × Bool)) (cd : Bool)
    (hc : C.cfg = Elab.configWith fr cd) (hf : C.opts.collectForms = false) :
    Lower.lowerFieldsRec (ss.map ExportSite.field ++ tail) st C =
      Lower.lowerFieldsRec tail (advanceExports ss st C) C :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.lowerExportPrefix ss tail st C fr cd hc hf

/-- Lowering tolerates arbitrary parser locations, including those on the export strings.
No index bound is needed to produce the symbolic fields. -/
theorem exportLocated (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (p : Module Loc) (hp : relocModule Loc.dummy p = exportAst ms slots) :
    Lower.lowerModule p = .ok (exportLowered ms slots) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportLocated ms slots hv hn p hp

/-- The lowered symbolic fields preserve each global's export list, including empty lists. -/
theorem exportGroups :
    globalExportGroups (exportLowered ms slots) = slots.map Slot.names :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportGroups ms slots

/-- Numbering from any nonwrapping offset agrees with the Core export section, in order. -/
theorem liftExports (k : Nat) (hcap : k + slots.length ≤ 2^32) :
    liftGlobalExports (slots.map Slot.names) k =
      (exportList slots k).map Bridge.toTargetExport :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.liftExports slots k hcap

/-- Production source readback through lowering. The final equality observes the inline
exports on symbolic globals, before the resolver runs. -/
theorem exportLower (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) :
    let m := exportCore ms slots
    let d := exportAst ms slots
    let t := exportLowered ms slots
    Convert.decompile m = .ok d ∧ ∃ s p, Render.render d = .ok s ∧
      parseString s = .ok p ∧ parseBytes s.toUTF8 = .ok p ∧ relocModule Loc.dummy p = d ∧
      RoundTrip.sourcePrefix m = .ok p ∧ Lower.lowerModule p = .ok t ∧
      liftGlobalExports (globalExportGroups t) 0 = m.exports.map Bridge.toTargetExport := by
  obtain ⟨hd, s, p, hr, hs, hb, he, hp⟩ := exportSource ms slots hv hn hcap
  exact ⟨hd, s, p, hr, hs, hb, he, hp, exportLocated ms slots hv hn p he,
    by rw [exportGroups]; exact liftExports slots 0 (by simpa using hcap)⟩

/-- Production resolution agrees with the plain Core embedding for arbitrary symbolic
bindings. Export names, order and indices agree exactly. Name metadata is separate. -/
theorem exportResolve (mems : List Param.MemGlobal.Row) (gs : List (Option String × Slot))
    (hcap : gs.length ≤ 2^32) :
    ∃ o, Resolve.module_ {} (exportText mems gs) = .ok o ∧
      Bridge.toTarget (exportCore (mems.map Prod.snd) (gs.map Prod.snd)) = .ok o.payload ∧
      o.payload.exports = (exportList (gs.map Prod.snd)).map Bridge.toTargetExport :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportResolve mems gs hcap

/-- The symbolic module produced by lowering resolves to a payload that projects to the
original Core module and its plain layout. This projection is independent of validation. -/
theorem exportProjection (hcap : slots.length ≤ 2^32) :
    let m := exportCore ms slots
    ∃ o, Resolve.module_ {} (exportLowered ms slots) = .ok o ∧
      Bridge.toTarget m = .ok o.payload ∧
      o.payload.exports = m.exports.map Bridge.toTargetExport ∧
      Bridge.toCoreModule o.payload = .ok (m, Bridge.Layout.plain m) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportProjection ms slots hcap

/-- The compiler premise of `Sections.pipeline` for every choice of parser locations. -/
theorem exportContract (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) (p : Module Loc)
    (hp : relocModule Loc.dummy p = exportAst ms slots) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      Bridge.toTarget (exportCore ms slots) = .ok o.payload :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportContract ms slots hv hn hcap p hp

/-- Recompilation of the located AST recovers the exact Core module. -/
theorem exportCompile (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) (p : Module Loc)
    (hp : relocModule Loc.dummy p = exportAst ms slots) :
    RoundTrip.compileCore p = .ok (exportCore ms slots) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportCompile ms slots hv hn hcap p hp

/-- Within the global index space, memory validity and distinct export names are
necessary and sufficient for exact Core readback through rendered Wax. -/
theorem exportPipeline_iff (hcap : slots.length ≤ 2^32) :
    RoundTrip.pipeline (exportCore ms slots) = .ok (exportCore ms slots) ↔
      (∀ mt ∈ ms, mt.Valid) ∧ (names slots).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportPipeline_iff ms slots hcap

open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe (encodeModule?)

/-! ## Binary entry and canonical output

`Encodes` is the independent Core binary grammar. It allows padded integers and custom
sections. The reader's limit of 50,000 locals per function is vacuous for these modules.
These results use the canonical Core writer `Binaryen.Exe.encodeModule?`, which uses
minimal integer encodings and omits custom and empty sections. They make no claim
about the full Wax target writer, output metadata or WAT. -/

/-- The grammar witness gives decoder success and the global index bound. -/
theorem exportReader (b : ByteArray) (he : Encodes b.data.toList (exportCore ms slots)) :
    Decode.decodeModule b = .ok (exportCore ms slots) ∧ slots.length ≤ 2^32 :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportReader ms slots b he

/-- Exact Core readback from any grammar encoding requires precisely valid memories
and pairwise distinct export names. -/
theorem exportGrammar_iff (b : ByteArray) (he : Encodes b.data.toList (exportCore ms slots)) :
    (∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ RoundTrip.compileCore p = .ok (exportCore ms slots)) ↔
      (∀ mt ∈ ms, mt.Valid) ∧ (names slots).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportGrammar_iff ms slots b he

/-- The byte decompiler emits the exact fields. Recompilation gives the same Core module,
and the optional result of re-encoding agrees with canonicalization of the input. -/
theorem exportGrammar (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (b : ByteArray) (he : Encodes b.data.toList (exportCore ms slots)) :
    let m := exportCore ms slots
    let d := exportAst ms slots
    Decode.decodeModule b = .ok m ∧
    ∃ s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ parseBytes s.toUTF8 = .ok p ∧ relocModule Loc.dummy p = d ∧
      RoundTrip.compileCore p = .ok m ∧
      (RoundTrip.compileCore p >>= encodeModule?).toOption = canonical? b :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportGrammar ms slots hv hn b he

/-- For valid memories, `ExportFits` characterizes Core writer success and the exact output.
Name uniqueness is required separately by validation. -/
theorem exportEncode_iff (hv : ∀ mt ∈ ms, mt.Valid) (bs : List UInt8) :
    encodeModule? (exportCore ms slots) = .ok bs ↔
      ExportFits ms slots ∧ bs = exportBytes ms slots :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportEncode_iff ms slots hv bs

/-- Canonical output depends on the represented module. Arbitrary input bytes can differ
from the canonical encoding. -/
theorem exportCanonical_iff (hv : ∀ mt ∈ ms, mt.Valid) (b : ByteArray)
    (he : Encodes b.data.toList (exportCore ms slots)) (bs : List UInt8) :
    canonical? b = some bs ↔ ExportFits ms slots ∧ bs = exportBytes ms slots :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportCanonical_iff ms slots hv b he bs

/-- With valid memories, distinct export names and `ExportFits`, the Core writer succeeds
and its own output round-trips byte for byte. -/
theorem exportFixpoint (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hf : ExportFits ms slots) :
    let m := exportCore ms slots
    let bs := exportBytes ms slots
    let b : ByteArray := ⟨bs.toArray⟩
    encodeModule? m = .ok bs ∧ Decode.decodeModule b = .ok m ∧
    ∃ s p, Convert.decompileBytes b = .ok (exportAst ms slots) ∧
      Render.render (exportAst ms slots) = .ok s ∧ parseString s = .ok p ∧
      RoundTrip.compileCore p = .ok m ∧ (RoundTrip.compileCore p >>= encodeModule?) = .ok bs ∧
      canonical? b = some bs :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.exportFixpoint ms slots hv hn hf

end Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
