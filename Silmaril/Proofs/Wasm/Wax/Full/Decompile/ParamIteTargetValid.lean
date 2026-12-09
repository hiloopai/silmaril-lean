module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms

@[expose] public section

/-! # Proofs: Wax's validator accepts the `if` model's payload

The checker steps are computed directly. `checkSeq_bcode32` is the step of a tree: from any
state, its code pushes one `i32`. It needs only that locals `0` and `1` are `i32` and that
`i32` matches itself, so it holds under any label stack. The `if` reuses it for the condition
and for both branches. `checkModule_itPayload` assembles the module verdict. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTargetValid

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Validate Silmaril.Wasm.Wax.Full.Target

/-- What the tree code needs of a context. -/
structure TreeCtx (C : Ctx) : Prop where
  l0 : C.locals[0]? = some .i32
  l1 : C.locals[1]? = some .i32
  refl : C.sub .i32 .i32 = true

theorem TreeCtx.withLabel {C : Ctx} (h : TreeCtx C) (L : List BValType) :
    TreeCtx (C.withLabel L) := ⟨h.l0, h.l1, h.refl⟩

theorem checkSeq_append (C : Ctx) :
    ∀ (s : St) (xs ys : List BInstr),
      checkSeq C s (xs ++ ys) = (checkSeq C s xs >>= fun s' => checkSeq C s' ys)
  | s, [], ys => by simp [checkSeq]
  | s, i :: xs, ys => by
    simp only [List.cons_append, checkSeq, bind_assoc]
    cases checkInstr C s i with
    | error e => rfl
    | ok s' => exact checkSeq_append C s' xs ys

theorem popT_push {C : Ctx} (h : TreeCtx C) (s : St) : C.popT .i32 (s.push [.i32]) = .ok s := by
  simp [Ctx.popT, St.push, St.pop, h.refl, pure, Except.pure, bind, Except.bind]

theorem finish_push {C : Ctx} (h : TreeCtx C) (ι : Array Bool) :
    C.finish [.i32] (St.push [.i32] { stk := [], init := ι }) = .ok () := by
  simp only [Ctx.finish, Ctx.popTs, List.foldr, bind, Except.bind, pure, Except.pure,
    popT_push h]
  rfl

theorem localGet_ok {C : Ctx} (h : TreeCtx C) (k : Fin 2) (s : St) :
    checkInstr C s (.localGet k.val) = .ok (s.push [.i32]) := by
  have hk : C.locals[k.val]? = some .i32 := by
    rcases k with ⟨_ | _ | _, hk⟩
    · exact h.l0
    · exact h.l1
    · omega
  simp [checkInstr, checkFlat, hk, defaultable, pure, Except.pure]

theorem binOp_ok {C : Ctx} (h : TreeCtx C) (o : Silmaril.Wasm.IntBinOp) (s : St) :
    checkInstr C ((s.push [.i32]).push [.i32]) (.binOp (tnum .i32 o)) = .ok (s.push [.i32]) := by
  have hp : plainType? C (.binOp (tnum .i32 o)) = some ([.i32, .i32], [.i32]) := by
    cases o <;> rfl
  rw [checkInstr_plain (by rfl), hp]
  simp only [Ctx.apply, Ctx.popTs, List.foldr, bind, Except.bind, pure, Except.pure,
    popT_push h]

/-- **The step of a tree**: from any state, a tree's code pushes one `i32`. -/
theorem checkSeq_bcode32 : ∀ (e : BTree) {C : Ctx} (s : St), TreeCtx C →
    checkSeq C s e.bcode32 = .ok (s.push [.i32])
  | .local k, C, s, h => by
    simp only [BTree.bcode32, checkSeq, localGet_ok h k s, bind, Except.bind, pure, Except.pure]
  | .bin o a b, C, s, h => by
    simp only [BTree.bcode32, checkSeq_append, checkSeq_bcode32 a s h,
      checkSeq_bcode32 b _ h, bind, Except.bind, checkSeq, binOp_ok h, pure, Except.pure]
  | .blk e, C, s, h => by
    simp only [BTree.bcode32, checkSeq, checkInstr, Ctx.blockSig, Ctx.valOk, ↓reduceIte,
      Ctx.popTs,
      List.foldr, bind, Except.bind, pure, Except.pure,
      checkSeq_bcode32 e _ (h.withLabel [.i32]), List.reverse_nil, List.map_nil]
    rw [finish_push h]

/-- **The step of the `if`**: with the condition's `i32` on top, both branches are checked
under the label `[i32]` and the `if` leaves one `i32`. -/
theorem checkInstr_if {C : Ctx} (h : TreeCtx C) (a b : BTree) (s : St) :
    checkInstr C (s.push [.i32]) (.if () (some (.valType .i32)) a.bcode32 b.bcode32) =
      .ok (s.push [.i32]) := by
  simp only [checkInstr, Ctx.blockSig, Ctx.valOk, ↓reduceIte, Ctx.popTs, List.foldr, bind,
    Except.bind, pure, Except.pure, popT_push h,
    checkSeq_bcode32 a _ (h.withLabel [.i32]), checkSeq_bcode32 b _ (h.withLabel [.i32]),
    List.reverse_nil, List.map_nil]
  rw [finish_push h]

/-- The body of the `if` model, from any state. -/
theorem checkSeq_itBcode {C : Ctx} (h : TreeCtx C) (c a b : BTree) (s : St) :
    checkSeq C s (itBcode c a b) = .ok (s.push [.i32]) := by
  simp only [itBcode, checkSeq_append, checkSeq_bcode32 c s h, bind, Except.bind, checkSeq,
    checkInstr_if h, pure, Except.pure]

/-! ## The function body -/

/-- **The body is accepted** in any context whose locals are the two `i32` parameters, whose
result is `i32`, and where `i32` matches itself. -/
theorem checkBody_itBcode {C : Ctx} (hl : C.locals = #[.i32, .i32]) (hr : C.returns = [.i32])
    (hs : C.sub .i32 .i32 = true) (c a b : BTree) : checkBody C 2 (itBcode c a b) = .ok () := by
  have h : TreeCtx { C with labels := [C.returns] } := ⟨by simp [hl], by simp [hl], hs⟩
  simp only [checkBody, uncovered?_eq_none, checkSeq_itBcode h, bind, Except.bind]
  rw [hr] at h ⊢
  rw [finish_push h]

/-! ## Proposals -/

theorem preorderList_append {R : Spelling} :
    ∀ a b : List (Instr R), preorderList (a ++ b) = preorderList a ++ preorderList b
  | [], b => rfl
  | i :: a, b => by simp [preorderList, preorderList_append a b]

theorem exprProposals_append (a b : List BInstr) :
    exprProposals (a ++ b) = exprProposals a ++ exprProposals b := by
  simp [exprProposals, preorderList_append]

theorem exprProposals_bcode32 : ∀ e : BTree, exprProposals e.bcode32 = []
  | .local k => rfl
  | .bin o a b => by
    simp only [BTree.bcode32, exprProposals_append, exprProposals_bcode32 a,
      exprProposals_bcode32 b]
    rfl
  | .blk e => by
    have := exprProposals_bcode32 e
    simp only [exprProposals] at this
    simp [BTree.bcode32, exprProposals, Instr.preorder, preorderList, this, Instr.ownProposals,
      BlockType.proposals, ValType.proposals]

theorem exprProposals_itBcode (c a b : BTree) : exprProposals (itBcode c a b) = [] := by
  have hc := exprProposals_bcode32 c
  have ha := exprProposals_bcode32 a
  have hb := exprProposals_bcode32 b
  simp only [exprProposals] at ha hb
  rw [itBcode, exprProposals_append, exprProposals_bcode32 c, List.nil_append]
  simp [exprProposals, Instr.preorder, preorderList, ha, hb, Instr.ownProposals,
    BlockType.proposals, ValType.proposals]

/-! ## The declarations, by kernel evaluation of one instance

The type section, the declarations and the function type do not depend on the body, so they
are the same for every tree triple (`rfl`). They are decided once, in the kernel, on `z`. -/

/-- A fixed instance of the payload. -/
def z : Module := itPayload (.local 0) (.local 0) (.local 0)

theorem ok_of_toBool {ε : Type} {e : Except ε Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem moduleCtx_eq (c a b : BTree) (cd : Bool) :
    moduleCtx (itPayload c a b) cd = moduleCtx z cd := rfl

/-- A helper naming the one fixed type of the merged `itPayload` (`itPayload_eq`, by `rfl`), so
that the type checks are decided on a closed term. -/
def itSub : BSubType :=
  { typ := .func { params := #[(none, .i32), (none, .i32)], results := #[.i32] },
    supertype := none, final := true, descriptor := none, describes := none }

theorem itSub_proposals : SubType.proposals itSub = [] := by decide +kernel

/-- The merged `itPayload`, with its type named `itSub`. -/
theorem itPayload_eq (c a b : BTree) : itPayload c a b =
    ({ types := [#[(none, itSub)]], functions := [0],
       exports := [{ name := "run", kind := .func, index := 0 }],
       code := [{ locals := [], body := itBcode c a b }] } : Module) := rfl

/-- The payload uses no proposal. -/
theorem proposals_itPayload (c a b : BTree) : (itPayload c a b).proposals = [] := by
  rw [itPayload_eq]
  simp [Module.proposals, exprProposals_itBcode, itSub_proposals]

theorem checkTypes_itPayload (c a b : BTree) : checkTypes (itPayload c a b).types = .ok () :=
  ok_of_toBool (by decide +kernel : (checkTypes [#[(none, itSub)]]).toBool = true)

theorem checkDecls_itPayload (c a b : BTree) (cd : Bool) :
    checkDecls (itPayload c a b) (moduleCtx (itPayload c a b) cd) = .ok () := by
  rw [moduleCtx_eq, show checkDecls (itPayload c a b) (moduleCtx z cd) =
    checkDecls z (moduleCtx z cd) from rfl]
  cases cd
  · exact ok_of_toBool (by decide +kernel)
  · exact ok_of_toBool (by decide +kernel)

theorem funcType_z (cd : Bool) :
    (moduleCtx z cd).funcType? 0 = some ([.i32, .i32], [.i32]) := by
  cases cd <;> decide +kernel

theorem sub_z (cd : Bool) : (moduleCtx z cd).sub .i32 .i32 = true := by
  cases cd <;> decide +kernel

theorem checkCodes_itPayload (c a b : BTree) (cd : Bool) :
    checkCodes (itPayload c a b) (moduleCtx (itPayload c a b) cd)
      (itPayload c a b).code.zipIdx = .ok () := by
  have hb := checkBody_itBcode (C := { moduleCtx z cd with
    locals := (([.i32, .i32] : List BValType) ++ []).toArray, returns := [.i32] })
    rfl rfl (sub_z cd) c a b
  rw [moduleCtx_eq]
  have hft : (moduleCtx z cd).funcType? ((itPayload c a b).functions[0]!) =
      some ([.i32, .i32], [.i32]) := funcType_z cd
  simp only [itPayload] at hft ⊢
  have hb' : checkBody { moduleCtx z cd with
      locals := (([.i32, .i32] : List BValType) ++ []).toArray, returns := [.i32] }
      ([.i32, .i32] : List BValType).length (itBcode c a b) = .ok () := hb
  simp only [List.zipIdx, checkCodes, checkCode, hft, List.all_nil, hb', ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

/-- **Wax's validator accepts the payload**, with or without custom descriptors. -/
theorem checkModule_itPayload (c a b : BTree) (cd : Bool) :
    checkModule (itPayload c a b) cd = .ok := by
  rw [checkModule_ok_iff]
  refine ⟨.inr (by simp [proposals_itPayload c a b]), ?_⟩
  simp only [checkCovered, checkTypes_itPayload, checkDecls_itPayload, checkCodes_itPayload,
    bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTargetValid
