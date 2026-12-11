module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections
open Param.FieldRoundTrip Param.FieldSeqParse

private theorem segments {d : Module Loc} (h : Readable d) :
    ∃ xs : List (FieldSeg × String), xs.map (fun x => x.1.target) = d ∧
      ∀ x ∈ xs, FieldRT x.1 x.2 := by
  induction d with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons f d ih =>
    obtain ⟨s, t, hs, ht⟩ := h f (List.mem_cons_self ..)
    obtain ⟨xs, he, hx⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    exact ⟨(s, t) :: xs, by simp [hs, he], List.forall_mem_cons.mpr ⟨ht, hx⟩⟩

theorem source {m : Wasm.Module} {d : Module Loc} (hf : Fields m d) (hr : Readable d) :
    ∃ s p, Render.render d = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = d ∧ RoundTrip.sourcePrefix m = .ok p := by
  obtain ⟨xs, rfl, hx⟩ := segments hr
  obtain ⟨s, p, hs, hp, he⟩ := parseString_render_fields xs hx
  exact ⟨s, p, hs, hp, he, RoundTrip.sourcePrefix_of_stages _ _ _ _
    (decompile_iff.mpr hf) hs hp⟩

theorem pipeline {m : Wasm.Module} {d : Module Loc} (hf : Fields m d) (hr : Readable d)
    (hl : ∀ p, relocModule Loc.dummy p = d → ∃ t o, Lower.lowerModule p = .ok t ∧
      Resolve.module_ {} t = .ok o ∧ Bridge.toTarget m = .ok o.payload) :
    RoundTrip.pipeline m = .ok m := by
  obtain ⟨_, p, _, _, he, hs⟩ := source hf hr
  obtain ⟨t, o, ht, ho, hb⟩ := hl p he
  simp only [RoundTrip.pipeline, hs, RoundTrip.compileCore, ht, ho,
    Bridge.toCoreModule_toTarget hb, bind, Except.bind]
  rfl

theorem memories (ms : List Wasm.MemoryType)
    (hv : ∀ mt ∈ ms, mt.Valid) :
    let m : Wasm.Module := { memories := ms }
    let d := ms.zipIdx.map (fun x => Convert.memField m x.2 x.1)
    (∀ b : ByteArray, Wasm.Binary.Core.Encodes b.data.toList m → Convert.decompileBytes b = .ok d) ∧
    ∃ s p, Render.render d = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = d ∧ RoundTrip.sourcePrefix m = .ok p := by
  intro m d
  have valid : Wasm.Validation.ModuleValid m := by
    have hm : ms.all Wasm.Validation.memCheck = true := by
      simpa [Wasm.Validation.memCheck, Wasm.Validation.memTypeCheck] using hv
    apply Wasm.Validation.validate?_isSome_iff.mp
    simp [Wasm.Validation.validate?, Wasm.Validation.checkModule?, m,
      Wasm.Validation.defaultCheckers, hm]
    with_unfolding_all rfl
  have hf : Fields m d := by
    obtain ⟨bs, hb, hflat⟩ := Stack.foldModule_of_valid valid
    have he : ExportOrder.ExportsInFieldOrder m := by
      simp [ExportOrder.ExportsInFieldOrder, Convert.loweredExports, m]
    refine ⟨⟨valid, he, by simp [m], rfl, rfl, rfl, rfl⟩, bs, hb, hflat,
      [], [], [], [], .nil, .nil, .nil, ?_, ?_⟩
    · simp [m]
    · simp [d, m]
  have hr : Readable d := by
    intro f h
    obtain ⟨⟨mt, i⟩, _, rfl⟩ := List.mem_map.mp h
    have hi := Param.MemPlainFuncSource.memIdent i ':' (by decide)
    have hrt := Param.MemPlain.fieldRT_mem _ (Param.MemPlain.waxAddr mt.address)
      (UInt64.ofNat mt.limits.min.val) (mt.limits.max.map fun x => UInt64.ofNat x.val) hi
    refine ⟨_, _, ?_, hrt⟩
    cases mt with
    | mk a lim => cases a <;> rfl
  refine ⟨fun b he => decompileBytes_iff.mpr ⟨m, he, ?_, hf⟩, source hf hr⟩
  simp [Wasm.Binary.Core.WithinLocalsLimit, m]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Source
