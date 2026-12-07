module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Defs

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: the `LFn` exact-bytes fixpoint

`XTrees`' generic encoder/decoder seam `xtreesModL_encode_decompileBytes` applies to
`lMod f = xtreesModL [("run", f.toX)]`. Its typing premise `xtypesOkL` holds for every `LFn`
(`xtypesOk_l`): every local is `int t`, and an `LTree` over them types to `int t`. The locals
count is `LFn.bounded`. The type and export bounds are constants. The code bound and the decoder's
locals limit stay explicit. The fixpoint then follows `DBytesFixpoint.fixpoint` with #9424's
`pipeline_l`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnBytes

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The locals of an `LFn`'s function, parameters first: all `int t`. -/
theorem localsTy (f : LFn) :
    ∀ k, k < 2 + f.nl →
      ([NumType.int f.t, .int f.t] ++ List.replicate f.nl (.int f.t))[k]? = some (.int f.t) := by
  intro k hk
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.some.injEq]
  rcases k with _ | _ | k
  · rfl
  · rfl
  · simp [List.getElem_append_right]

theorem ty_toX (f : LFn) (sigs : List NumSig) :
    ∀ e : LTree (2 + f.nl),
      (e.toX f.t).ty? ([NumType.int f.t, .int f.t] ++ List.replicate f.nl (.int f.t)) sigs =
        some (.int f.t)
  | .local k => by simp only [LTree.toX, XTree.ty?]; exact localsTy f k.val k.isLt
  | .bin o a b => by
    simp only [LTree.toX, XTree.ty?, ty_toX f sigs a, ty_toX f sigs b, and_self, ↓reduceIte]

theorem localTy_l (f : LFn) (k : Nat) (hk : k < 2 + f.nl) :
    localTy? [NumType.int f.t, .int f.t] (List.replicate f.nl (.int f.t)) k = some (.int f.t) := by
  unfold localTy?
  by_cases h : k < 2
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, h, ↓reduceIte]
    rcases k with _ | _ | k
    · rfl
    · rfl
    · omega
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, h, ↓reduceIte]
    rw [List.getElem?_replicate]; simp; omega

/-- **Every `LFn` is well typed** for the `XTrees` encoder seam. -/
theorem xtypesOk_l (f : LFn) : xtypesOkL [("run", f.toX)] = true := by
  simp only [xtypesOkL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, LFn.toX]
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨w', -, rfl⟩ := hw
    simp only [xsetOk, localTy_l f w'.1.val w'.1.isLt, ty_toX, beq_self_eq_true]
  · simp only [ty_toX, beq_iff_eq]

/-- **Encoder bytes to `decompileBytes`** for `lMod f`, within the code bound and the decoder's
locals limit. -/
theorem encode_decompileBytes_l (f : LFn) (hcode : xModCodeBound [("run", f.toX)] < 2 ^ 32)
    (hnl : f.nl ≤ Binary.Core.Decode.maxLocals) :
    ∃ bs, Binaryen.Exe.encodeModule? (lMod f) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", f.toX)]) := by
  refine xtreesModL_encode_decompileBytes [("run", f.toX)] (by simp) ?_ (xtypesOk_l f) ?_ ?_
    hcode ?_
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    have := f.bounded
    simpa [LFn.toX] using this
  · simp [xModTypeBound, xTypeEntryBound, LFn.toX]
  · simp [xModExportBound, xExportEntryBound]; decide
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    simpa [LFn.toX] using hnl

/-- **The `LFn` exact-bytes fixpoint.** -/
theorem fixpoint (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997)
    (her : f.e.NoRot) (hed : f.e.depth ≤ 99999)
    (hcode : xModCodeBound [("run", f.toX)] < 2 ^ 32)
    (hnl : f.nl ≤ Binary.Core.Decode.maxLocals) :
    ∃ bs str p, Binaryen.Exe.encodeModule? (lMod f) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (lMod f) ∧
      Binaryen.Exe.encodeModule? (lMod f) = .ok bs := by
  obtain ⟨bs, henc, hdec⟩ := encode_decompileBytes_l f hcode hnl
  obtain ⟨str, p, hd, hr, hp, -⟩ := sourcePrefix_l f
  have hpipe := pipeline_l f hwr hwd her hed
  have hsp : RoundTrip.sourcePrefix (lMod f) = .ok p := by
    simp [RoundTrip.sourcePrefix, hd, hr, hp, Except.mapError, bind, Except.bind]
  have hc : RoundTrip.compileCore p = .ok (lMod f) := by
    simpa [RoundTrip.pipeline, hsp, bind, Except.bind] using hpipe
  exact ⟨bs, str, p, henc, hdec, hr, hp, hc, henc⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnBytes
