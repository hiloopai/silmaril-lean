module

public import Silmaril.Elf.LeafBundle.Defs
public import Silmaril.X86.PureLeaf.Thms
public import Silmaril.X86.PureLeaf.CFG.Thms
public import Silmaril.X86.FramedLeaf.Thms
public import Silmaril.X86.FramedLeaf.Spill.Thms
public import Silmaril.X86.BufferLeaf.Thms
public import Silmaril.X86.BufferLeaf.IR.Thms

public section

namespace Silmaril.Proofs.Elf.LeafBundle

open Silmaril.Elf.LeafBundle
open Silmaril.Semantics.ModuleTranslation
open Silmaril.X86

private theorem cfg_syntax {f : PureLeaf.FunctionObject} {p : PureLeaf.CFG.Program}
    (h : PureLeaf.CFG.check f p = true) : CfgSyntax f p := by
  simp only [PureLeaf.CFG.check, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, fun node mem => and_assoc.mp (h.2 node mem)⟩

private theorem buffer_syntax {slice : Slice} {rule : BufferLeaf.Rule} {body : BufferBody}
    (h : checkBufferBody slice rule body = true) : BufferSyntax slice rule body := by
  cases body with
  | recipe ir =>
    simpa [checkBufferBody, BufferSyntax, BufferLeaf.checkObject, Slice.bufferObject,
      BufferLeaf.Rule.encoding] using h
  | spilled ir =>
    obtain ⟨pinned, recipe⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨FramedLeaf.Spill.check_iff.mp pinned, of_decide_eq_true recipe⟩

theorem checkBody_sound {signature : Signature} {slice : Slice} {body : Body signature}
    (h : checkBody signature slice body = true) : BodySyntax signature slice body := by
  simp only [checkBody, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, by simpa using h.1.2, ?_⟩
  cases signature with
  | registers =>
    cases body with
    | straight ops => exact PureLeaf.check_registers_relates h.2
    | cfg p => exact cfg_syntax h.2
    | framed ops => exact FramedLeaf.check_relates h.2
    | spilled rule =>
      obtain ⟨registers, pinned⟩ := Bool.and_eq_true_iff.mp h.2
      exact ⟨registers, FramedLeaf.Spill.check_iff.mp pinned⟩
  | readBE32 => exact buffer_syntax h.2
  | writeBE32 => exact buffer_syntax h.2

private theorem buffer_runtime {slice : Slice} {rule : BufferLeaf.Rule} {body : BufferBody}
    (h : checkBufferBody slice rule body = true) : BufferRuntime slice rule body := by
  cases body with
  | recipe ir =>
    obtain ⟨object, recipe⟩ := Bool.and_eq_true_iff.mp h
    rw [BufferRuntime, of_decide_eq_true recipe]
    exact ⟨BufferLeaf.checkObject_sound object, BufferLeaf.IR.recipe_sound rule⟩
  | spilled ir =>
    obtain ⟨pinned, recipe⟩ := Bool.and_eq_true_iff.mp h
    rw [BufferRuntime, of_decide_eq_true recipe]
    exact ⟨FramedLeaf.Spill.check_iff.mp pinned, FramedLeaf.Spill.correct _,
      BufferLeaf.IR.recipe_sound rule⟩

theorem checkBody_runtime {signature : Signature} {slice : Slice} {body : Body signature}
    (h : checkBody signature slice body = true) : BodyRuntime signature slice body := by
  have check := (Bool.and_eq_true_iff.mp h).2
  cases signature with
  | registers =>
    cases body with
    | straight ops => exact @PureLeaf.check_registers_sound slice.functionObject ops check
    | cfg p => exact @PureLeaf.CFG.check_sound slice.functionObject p check
    | framed ops => exact @FramedLeaf.check_sound slice.functionObject ops check
    | spilled rule =>
      have pinned := FramedLeaf.Spill.check_iff.mp (Bool.and_eq_true_iff.mp check).2
      exact ⟨by simpa [Slice.functionObject, PureLeaf.FunctionObject.body] using pinned,
        FramedLeaf.Spill.correct rule⟩
  | readBE32 => exact buffer_runtime check
  | writeBE32 => exact buffer_runtime check

theorem offeredRow_checked {artifact : Artifact} {offer : OfferedRow} {slice : Slice}
    {extent : Extent} {body : Body offer.row.declaration.signature}
    (h : offer.check artifact = true) (bound : offer.Binds slice extent body) :
    slice.check artifact = true ∧ slice.extent = extent ∧
      checkBody offer.row.declaration.signature slice body = true := by
  simp only [OfferedRow.check, bound.1, bound.2, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

private theorem offeredRow_sound {artifact : Artifact} {offer : OfferedRow}
    (h : offer.check artifact = true) :
    (offer.receipt.slice, offer.target) ∈ translation offer.row.declaration.signature := by
  cases hout : offer.outcome with
  | missing | unsupported =>
    simp only [OfferedRow.target, hout]
    change True
    trivial
  | translated extent body =>
    cases hs : offer.receipt.slice with
    | none => simp [OfferedRow.check, hs, hout] at h
    | some slice =>
      have hbody := (offeredRow_checked h ⟨hs, hout⟩).2.2
      simp only [OfferedRow.target, hout]
      exact checkBody_sound hbody

private theorem transport_target {s t : Signature} (h : s = t) {src : Option Slice}
    {target : Option (Body s)} (translated : (src, target) ∈ translation s) :
    (src, cast (congrArg (fun sig => Option (Body sig)) h) target) ∈ translation t := by
  subst t
  exact translated

private theorem build_sound {manifest : Manifest} {build : Build}
    (h : build.check manifest = true) :
    build.rows.map (·.row) = manifest.rows ∧
      build.interface manifest.imports = manifest.interface ∧
      (build.source manifest.imports, build.target manifest.imports) ∈
        Module.rel translation (build.interface manifest.imports) := by
  simp only [Build.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.2.2, ?_, ?_⟩
  · simp [Build.interface, Manifest.interface, ← h.1.2.2, List.map_map, Function.comp_def]
  · intro slot
    have mem : build.getRow slot ∈ build.rows := List.getElem_mem _
    exact transport_target (build.signature_getRow slot).symm (offeredRow_sound (h.2 _ mem))

theorem bundle_sound {manifest : Manifest} {inventory : List BuildReceipt} {bundle : Bundle}
    (h : bundle.check manifest inventory = true) : bundle.Valid manifest inventory := by
  simp only [Bundle.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨manifestOK, name⟩, _⟩, ids, hashes, inventoryEq⟩, allBuilds⟩ := h
  simp only [Manifest.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at manifestOK
  exact ⟨name, manifestOK.1.2, List.isEmpty_iff.mp (by simpa using manifestOK.1.1.2),
    fun row mem => (manifestOK.2 row mem).2, inventoryEq, ids, hashes,
    fun build mem => build_sound (allBuilds build mem)⟩

theorem bundle_row_checked {manifest : Manifest} {inventory : List BuildReceipt}
    {bundle : Bundle} {build : Build} {offer : OfferedRow} {slice : Slice} {extent : Extent}
    {body : Body offer.row.declaration.signature}
    (h : bundle.check manifest inventory = true) (member : build ∈ bundle.builds)
    (row : offer ∈ build.rows) (bound : offer.Binds slice extent body) :
    slice.check build.artifact = true ∧ slice.extent = extent ∧
      checkBody offer.row.declaration.signature slice body = true := by
  have buildOK := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 build member
  exact offeredRow_checked (List.all_eq_true.mp (Bool.and_eq_true_iff.mp buildOK).2 offer row) bound

end Silmaril.Proofs.Elf.LeafBundle
