module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalI64RoundTrip

@[expose] public section

/-! # Proofs: the exported constant `i32` function round-trips -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

theorem textSeg_constFn (i : Nat) (name : String) (b : BitVec 32) :
    TextSeg (fnFieldText i (Literal.intSpelling b) name) (fieldKinds i name b) :=
  fun _ _ _ hX => ⟨_, Proofs.Wasm.Wax.Full.LexInt.ManyConst.seg_field i name b hX⟩

theorem fieldRT_constFn (i : Nat) (name : String) (b : BitVec 32) :
    FieldRT (constFnSeg i name b) (fnFieldText i (Literal.intSpelling b) name) :=
  ⟨Silmaril.Wasm.Wax.Full.Decompile.Param.field_constFn i (name, b),
    Proofs.Wasm.Wax.Full.LexInt.ManyConst.field_ascii i name b, textSeg_constFn i name b,
    constFnSeg_ok i name b⟩

/-- One field of the mixed family: an import, a defined `i32`/`i64` constant global, or an
exported constant `i32` function. -/
def MixedFnRT (p : FieldSeg × String) : Prop :=
  MixedRT64 p ∨
  (∃ i name b, p = (constFnSeg i name b, fnFieldText i (Literal.intSpelling b) name))

theorem parseString_render_mixedFn (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, MixedFnRT p) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with hm | ⟨i, name, b, rfl⟩
  · rcases hm with hm | ⟨isMut, g, b, hg, rfl⟩
    · rcases hm with ⟨m, f, t, hf, ht, rfl⟩ | ⟨m, isMut, g, T, hg, rfl⟩ | ⟨isMut, g, b, hg, rfl⟩
      · exact fieldRT_fnImport m f t hf ht
      · exact fieldRT_globalImport m isMut g T hg
      · exact GlobalRoundTrip.fieldRT_i32Global isMut g b hg
    · exact GlobalI64RoundTrip.fieldRT_i64Global isMut g b hg
  · exact fieldRT_constFn i name b

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip
