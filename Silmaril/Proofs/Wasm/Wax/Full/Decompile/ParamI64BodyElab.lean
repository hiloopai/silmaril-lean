module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64BodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabFrame.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64PositiveCast.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferRun.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PipelineI64.Thms

@[expose] public section

/-! # Proofs: production elaboration of the `() → i64` literal body

* `castDispatch`: #9225's `i64Cast_positive_dispatch` and `i64Cast_negative_dispatch`, read as one
  equation onto `typedI64Lit` and the three-root store.
* `elabFuncWith_constI64`: #9239's frame setup (`elabFuncWith_i64_setup`), then
  `elabFuncWithBody`. The label push and pop, one `seqWith` step (`seqWith_single`), no retag, and
  `checkValues` of cell 2 against the result cell 0, both `i64` (`checkValues_num`).
* `valType_leaf`, `elabPremise`: the output facts the pipeline premise reads.
* `compileCore_constI64AstAt`, `pipeline_constI64`: `PipelineI64`'s theorems with the premise
  discharged.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.I64BodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev finalStore : Store := constI64ElabFinalStore

abbrev typedAtLit (b : BitVec 64) (lo lop li lc : Loc) : TypedInstr :=
  constI64ElabTyped b lo lop li lc

theorem castDispatch (refs : List (String × String × Bool)) (fuel : Nat) (env : ModuleEnv)
    (s : State) (b : BitVec 64) (lo lop li lc : Loc)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 3) (i64LitAt b lo lop li lc)).run env).run s =
      .ok (typedAtLit b lo lop li lc, { s with store := finalStore }) := by
  by_cases hneg : b.toInt < 0
  · rw [i64Cast_negative_dispatch refs fuel env s b lo lop li lc hneg hs]
    simp [typedAtLit, constI64ElabTyped, typedI64Lit, typedI64Inner, typedI64Leaf, hneg, finalStore,
      constI64ElabFinalStore, hs]
  · rw [i64Cast_positive_dispatch refs fuel env s b lo lop li lc hneg hs]
    simp [typedAtLit, constI64ElabTyped, typedI64Lit, typedI64Inner, typedI64Leaf, hneg, finalStore,
      constI64ElabFinalStore, hs]

theorem holeEvents_i64Lit (b : BitVec 64) (lo lop li lc : Loc) :
    (holeEvents (i64LitAt b lo lop li lc)).filter (·.1) = [] := by
  have hint : ∀ (s : String) (l : Loc) (h : Hints),
      holeEvents (.mk (.int s) l h) = [(false, l)] := by
    intro s l h; rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  have hneg : ∀ (s : String) (op : Located UnOp) (l l' : Loc) (h h' : Hints),
      holeEvents (.mk (.unOp op (.mk (.int s) l' h')) l h) = [(false, l'), (false, l)] := by
    intro s op l l' h h'; rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, hint]
  simp only [i64LitAt, intLitAt64]
  split <;> (rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix,
    holeEvents.children, hint, hneg])

theorem typedAtLit_cells (b : BitVec 64) (lo lop li lc : Loc) :
    (typedAtLit b lo lop li lc).info.cells = #[2] := rfl

/-- **The production `() → i64` function on a located `i64` literal body**, both signs. -/
theorem elabFuncWith_constI64 (refs : List (String × String × Bool)) (env : ModuleEnv)
    (b : BitVec 64) (lo lop li lc lf : Loc) :
    Elab.run env (elabFuncWith (configWith refs false) [] [.i64] [i64LitAt b lo lop li lc] lf
      none) = .ok ([typedAtLit b lo lop li lc], finalStore) := by
  rw [elabFuncWith_i64_setup]
  let cfg := configWith refs false
  let s : State := constI64ElabSeqState
  have hj := castDispatch refs 99997 env
    { s with reachable := true, holes := [], blockArgs := #[] } b lo lop li lc rfl
  have hseq := Param.seqWith_single (elabWith cfg) (i64LitAt b lo lop li lc)
    (some (⟨.i64, none⟩, elabCheckedWith cfg)) env s _ _ 2 (holeEvents_i64Lit b lo lop li lc)
    rfl (by simp only [i64LitAt, intLitAt64]; split <;> rfl) rfl rfl hj
    (typedAtLit_cells b lo lop li lc) rfl rfl
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := resolveValType_i64 env lf constI64ElabSetupState
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run, StateT.run]
  erw [hseq]
  simp only [s, constI64ElabSeqState]
  have hret : ∀ b', retagLastBlock [typedAtLit b lo lop li lc] #[2] b' #[0] = false := by
    intro b'; cases b' <;> rfl
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv : ∀ (h : Hooks) (σ : State), σ.store = finalStore →
      checkValues h lf #[2] #[0] env σ = .ok ((), σ) := by
    intro h σ hσ
    have := Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.checkValues_num h lf 2 0
      env σ .i64 none none (Or.inr rfl) (by rw [hσ]; rfl) (by rw [hσ]; rfl)
    simpa only [ReaderT.run, StateT.run] using this
  rw [hcv _ _ rfl]
  rfl

/-- The leaf reads `i64` in the final store, under any type information. -/
theorem valType_leaf (b : BitVec 64) (lo li : Loc) (info : TypeInfo) :
    Typing.valType? ⟨finalStore, info⟩ (typedI64Leaf b ⟨#[1], lo⟩ ⟨#[1], li⟩ {} {}) =
      some .i64 := by
  unfold typedI64Leaf; split <;>
    simp [Typing.valType?, Typing.types, Store.get, Store.find, Store.find.go, finalStore,
      constI64ElabFinalStore,
      InferredType.default?, Typing.unpack, Instr.info]

/-- **The located-body premise of `pipeline_constI64_of`, discharged.** -/
theorem elabPremise (b : BitVec 64) (lf lo lop li lc : Loc) :
    ∃ (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) (store : Elab.Store),
      Elab.run constI64Env
          (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.i64]
            [i64LitAt b lo lop li lc] lf none) =
        .ok ([typedI64Lit b op a ai ac h hi hc], store) ∧
      op.desc = .neg ∧ Lower.Hints.isEmpty h = true ∧ Lower.Hints.isEmpty hc = true ∧
      Typing.valType?
          ⟨store, { remap := (constI64FieldCtx b).info.remap,
                    structFields := (constI64FieldCtx b).info.structFields }⟩
          (typedI64Leaf b a ai h hi) = some .i64 :=
  ⟨⟨.neg, lop⟩, ⟨#[1], lo⟩, ⟨#[1], li⟩, ⟨#[2], lc⟩, {}, {}, {}, finalStore,
    elabFuncWith_constI64 _ constI64Env b lo lop li lc lf, rfl, rfl, rfl, valType_leaf b lo li _⟩

/-- The located compile-back, with no premise. -/
theorem compileCore_constI64AstAt (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Decompile.RoundTrip.compileCore (constI64AstAt b ls lc) = .ok (constI64 b) :=
  compileCore_constI64AstAt_of b ls lc (elabPremise b ls.fnField ls.lo ls.lop ls.li lc)

/-- **The production `i64` constant round trip**, for every `b`, with no premise. -/
theorem pipeline_constI64 (b : BitVec 64) :
    Decompile.RoundTrip.pipeline (constI64 b) = .ok (constI64 b) :=
  pipeline_constI64_of b (elabPremise b)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.I64BodyElab
