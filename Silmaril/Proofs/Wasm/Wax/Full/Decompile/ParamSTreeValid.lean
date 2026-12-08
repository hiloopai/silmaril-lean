module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTargetValid

@[expose] public section

/-! # Proofs: Wax's validator accepts the nested `STree` payload

See `Silmaril.Wasm.Wax.Full.Decompile.Param.STreeValid.Thms` for the statements. The checker steps
are #9560's (`IteTargetValid`): `TreeCtx`, `localGet_ok`, `binOp_ok`, `popT_push`, `finish_push`
and `checkSeq_append`, reused read-only. `checkSeq_st` is a structural induction on `STree`. A
block and an `if` check their bodies under one more `[i32]` label, which `TreeCtx.withLabel`
keeps. The module verdict assembles them as #9560 does, deciding the body-independent parts once
in the kernel on a fixed instance. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeValidP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
open Silmaril.Wasm.Wax.Full.Validate Silmaril.Wasm.Wax.Full.Target
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTargetValid

/-- **The step of a tree**: from any state, under any label stack, a tree's code pushes one
`i32`. -/
theorem checkSeq_st : ∀ (e : STree) {C : Ctx} (s : St), TreeCtx C →
    checkSeq C s (stBcode e) = .ok (s.push [.i32])
  | .local k, C, s, h => by
    simp only [stBcode, checkSeq, localGet_ok h k s, bind, Except.bind, pure, Except.pure]
  | .bin o a b, C, s, h => by
    simp only [stBcode, checkSeq_append, checkSeq_st a s h,
      checkSeq_st b _ h, bind, Except.bind, checkSeq, binOp_ok h, pure, Except.pure]
  | .blk e, C, s, h => by
    simp only [stBcode, checkSeq, checkInstr, Ctx.blockSig, Ctx.valOk, ↓reduceIte,
      Ctx.popTs, List.foldr, bind, Except.bind, pure, Except.pure,
      checkSeq_st e _ (h.withLabel [.i32]), List.reverse_nil, List.map_nil]
    rw [finish_push h]
  | .ite c a b, C, s, h => by
    have hif : checkInstr C (s.push [.i32])
        (.if () (some (.valType .i32)) (stBcode a) (stBcode b)) = .ok (s.push [.i32]) := by
      simp only [checkInstr, Ctx.blockSig, Ctx.valOk, ↓reduceIte, Ctx.popTs, List.foldr, bind,
        Except.bind, pure, Except.pure, popT_push h,
        checkSeq_st a _ (h.withLabel [.i32]), checkSeq_st b _ (h.withLabel [.i32]),
        List.reverse_nil, List.map_nil]
      rw [finish_push h]
    simp only [stBcode, checkSeq_append, checkSeq_st c s h, bind, Except.bind, checkSeq, hif,
      pure, Except.pure]

/-- **The body is accepted** with the two `i32` parameters as locals and result `i32`. -/
theorem checkBody_st {C : Ctx} (hl : C.locals = #[.i32, .i32]) (hr : C.returns = [.i32])
    (hs : C.sub .i32 .i32 = true) (e : STree) : checkBody C 2 (stBcode e) = .ok () := by
  have h : TreeCtx { C with labels := [C.returns] } := ⟨by simp [hl], by simp [hl], hs⟩
  simp only [checkBody, uncovered?_eq_none, checkSeq_st e _ h, bind, Except.bind]
  rw [hr] at h ⊢
  rw [finish_push h]

theorem exprProposals_st : ∀ e : STree, exprProposals (stBcode e) = []
  | .local k => rfl
  | .bin o a b => by
    simp only [stBcode, exprProposals_append, exprProposals_st a, exprProposals_st b]
    rfl
  | .blk e => by
    have := exprProposals_st e
    simp only [exprProposals] at this
    simp [stBcode, exprProposals, Instr.preorder, preorderList, this, Instr.ownProposals,
      BlockType.proposals, ValType.proposals]
  | .ite c a b => by
    have ha := exprProposals_st a
    have hb := exprProposals_st b
    simp only [exprProposals] at ha hb
    rw [stBcode, exprProposals_append, exprProposals_st c, List.nil_append]
    simp [exprProposals, Instr.preorder, preorderList, ha, hb, Instr.ownProposals,
      BlockType.proposals, ValType.proposals]

/-! ## The declarations, by kernel evaluation of one instance -/

/-- A fixed instance of the payload. -/
def zS : Module := oneFuncPayload (stBcode (.local 0))

theorem moduleCtx_eq (e : STree) (cd : Bool) :
    moduleCtx (oneFuncPayload (stBcode e)) cd = moduleCtx zS cd := rfl

/-- The one-function payload, with its type named `itSub`. -/
theorem payload_eq (e : STree) : oneFuncPayload (stBcode e) =
    ({ types := [#[(none, itSub)]], functions := [0],
       exports := [{ name := "run", kind := .func, index := 0 }],
       code := [{ locals := [], body := stBcode e }] } : Module) := rfl

theorem proposals_st (e : STree) : (oneFuncPayload (stBcode e)).proposals = [] := by
  rw [payload_eq]
  simp [Module.proposals, exprProposals_st, itSub_proposals]

theorem checkTypes_st (e : STree) : checkTypes (oneFuncPayload (stBcode e)).types = .ok () :=
  ok_of_toBool (by decide +kernel : (checkTypes [#[(none, itSub)]]).toBool = true)

theorem checkDecls_st (e : STree) (cd : Bool) :
    checkDecls (oneFuncPayload (stBcode e)) (moduleCtx (oneFuncPayload (stBcode e)) cd) =
      .ok () := by
  rw [moduleCtx_eq, show checkDecls (oneFuncPayload (stBcode e)) (moduleCtx zS cd) =
    checkDecls zS (moduleCtx zS cd) from rfl]
  cases cd
  · exact ok_of_toBool (by decide +kernel)
  · exact ok_of_toBool (by decide +kernel)

theorem funcType_zS (cd : Bool) :
    (moduleCtx zS cd).funcType? 0 = some ([.i32, .i32], [.i32]) := by
  cases cd <;> decide +kernel

theorem sub_zS (cd : Bool) : (moduleCtx zS cd).sub .i32 .i32 = true := by
  cases cd <;> decide +kernel

theorem checkCodes_st (e : STree) (cd : Bool) :
    checkCodes (oneFuncPayload (stBcode e)) (moduleCtx (oneFuncPayload (stBcode e)) cd)
      (oneFuncPayload (stBcode e)).code.zipIdx = .ok () := by
  have hb := checkBody_st (C := { moduleCtx zS cd with
    locals := (([.i32, .i32] : List BValType) ++ []).toArray, returns := [.i32] })
    rfl rfl (sub_zS cd) e
  rw [moduleCtx_eq]
  have hft : (moduleCtx zS cd).funcType? ((oneFuncPayload (stBcode e)).functions[0]!) =
      some ([.i32, .i32], [.i32]) := funcType_zS cd
  simp only [oneFuncPayload] at hft ⊢
  have hb' : checkBody { moduleCtx zS cd with
      locals := (([.i32, .i32] : List BValType) ++ []).toArray, returns := [.i32] }
      ([.i32, .i32] : List BValType).length (stBcode e) = .ok () := hb
  simp only [List.zipIdx, checkCodes, checkCode, hft, List.all_nil, hb', ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

/-- **Wax's validator accepts the payload**, with or without custom descriptors. -/
theorem checkModule_st (e : STree) (cd : Bool) :
    checkModule (stOut e).payload cd = .ok := by
  show checkModule (oneFuncPayload (stBcode e)) cd = .ok
  rw [checkModule_ok_iff]
  refine ⟨.inr (by simp [proposals_st e]), ?_⟩
  simp only [checkCovered, checkTypes_st, checkDecls_st, checkCodes_st, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeValidP
