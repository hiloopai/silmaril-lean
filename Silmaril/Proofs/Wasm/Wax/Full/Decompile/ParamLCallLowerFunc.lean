module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallLowerPasses
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc.Thms

@[expose] public section

/-! # Proofs: `lowerFuncWith` on a located function with declared locals

As `KTreesLowerFunc.lowerFuncWith_kfnAt`, with the declared locals: if the typed body lowers,
from the production entry state, to code flattening to `m.body` with allocated locals whose
reversal is `locLocals m.t m.nl`, then production `lowerFuncWith` returns `mfnLowered`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerFunc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem funcType_k (remap : String → String) (t : Silmaril.Wasm.IntType) (L : KFnLocs) :
    Lower.funcType remap ⟨[⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)), L.p0⟩,
      ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t)), L.p1⟩],
      [Convert.numType (.int t)]⟩ =
      { params := #[(some (Convert.localName 0), tval t), (some (Convert.localName 1), tval t)],
        results := #[tval t] } := by
  cases t <;> rfl

/-- The export attribute of a located function field. -/
def kattr (name : String) (lv sp : Loc) : Attribute :=
  { name := "export", value := some (.mk (.string none name.toUTF8.toList) lv {}),
    guard := none, span := sp }

theorem lowerFuncWith_mfn (lanes : List Lower.LowerLane) (store : Elab.Store)
    (info : TypeInfo) (hremap : ∀ n, info.remap n = n) (i : Nat) (m : MFn) (name : String)
    (L : KFnLocs) (typed : List TypedInstr) (cs : List (List Target.TInstr)) (st : Lower.LState)
    (hcode : ((typed.mapM (Lower.lowerWith lanes)).run ⟨store, info⟩).run
      (Fragment.lowerEntry none
        [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int m.t)), L.p0⟩,
         ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int m.t)), L.p1⟩]) = .ok (cs, st))
    (hcs : cs.flatten = m.body) (hst : st.allocated.reverse = locLocals m.t m.nl) :
    Lower.lowerFuncWith lanes ⟨store, info⟩ ⟨Convert.funcName i, L.id⟩
      (some ⟨Convert.typeName (tyNum m.t), L.ty⟩)
      (some ⟨[⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int m.t)), L.p0⟩,
        ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int m.t)), L.p1⟩],
        [Convert.numType (.int m.t)]⟩)
      typed [kattr name L.attrVal L.attrSpan] none = .ok (mfnLowered i m name) := by
  unfold Lower.lowerFuncWith
  simp only [Option.map_some, Option.getD_some]
  have h0 := hcode
  simp only [Fragment.lowerEntry] at h0
  simp only [Option.map_none, Option.toList_none, List.foldl_cons, List.foldl_nil,
    Fragment.lowerParam] at h0 ⊢
  rw [h0]
  simp only [bind, Except.bind, pure, Except.pure, Lower.index, hremap, funcType_k,
    kattr, exports_kfnAt, hcs, hst]
  rfl

/-- **`MFnLowers` from its two halves**: elaboration (`hel`) and typed-body lowering from the
production entry state (`hcode`), flattening to `m.body` with the declared locals allocated. -/
theorem mFnLowers_of (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (m : MFn)
    (name : String) (L : KFnLocs) (hremap : ∀ n, C.info.remap n = n)
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr))
    (st : Lower.LState)
    (hel : Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int m.t)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int m.t))]
        [Convert.numType (.int m.t)] L.body L.field none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith C.lanes)).run
      ⟨store, { C.info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none
        [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int m.t)), L.p0⟩,
         ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int m.t)), L.p1⟩]) = .ok (cs, st))
    (hcs : cs.flatten = m.body) (hst : st.allocated.reverse = locLocals m.t m.nl) :
    MFnLowers C E i m name L := by
  unfold MFnLowers
  refine ⟨typed, store, hel, ?_⟩
  exact lowerFuncWith_mfn C.lanes store { C.info with sideRemap := fun _ _ => none } hremap i m
    name L typed cs st hcode hcs hst

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerFunc
