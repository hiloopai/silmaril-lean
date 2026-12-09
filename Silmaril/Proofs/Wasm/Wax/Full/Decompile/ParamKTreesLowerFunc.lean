module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerPasses
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs

@[expose] public section

/-! # Proofs: `lowerFuncWith` on a located profile function, from its typed-body lowering -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix

theorem funcType_k (remap : String → String) (t : Silmaril.Wasm.IntType) (L : KFnLocs) :
    Lower.funcType remap ⟨[⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)), L.p0⟩,
      ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t)), L.p1⟩],
      [Convert.numType (.int t)]⟩ =
      { params := #[(some (Convert.localName 0), tval t), (some (Convert.localName 1), tval t)],
        results := #[tval t] } := by
  cases t <;> rfl

theorem compilationPriority_kattr (name : String) (lv sp : Loc) :
    Lower.compilationPriority [kattr name lv sp] = none := rfl

/-- **`lowerFuncWith` on function `i`'s located field.** Suppose the typed body lowers, from the
production entry state, to code `cs` whose flattening is `c.tcode`, with no allocated local.
Then production `lowerFuncWith`, with the identity remap, returns exactly `kfnLowered`. -/
theorem lowerFuncWith_kfnAt (lanes : List Lower.LowerLane) (store : Elab.Store)
    (info : TypeInfo) (hremap : ∀ n, info.remap n = n) (i : Nat) (t : Silmaril.Wasm.IntType)
    (c : KTree t) (name : String) (L : KFnLocs) (typed : List TypedInstr)
    (cs : List (List Target.TInstr)) (st : Lower.LState)
    (hcode : ((typed.mapM (Lower.lowerWith lanes)).run ⟨store, info⟩).run
      (Fragment.lowerEntry none
        [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)), L.p0⟩,
         ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t)), L.p1⟩]) = .ok (cs, st))
    (hcs : cs.flatten = c.tcode) (hst : st.allocated = []) :
    Lower.lowerFuncWith lanes ⟨store, info⟩ ⟨Convert.funcName i, L.id⟩
      (some ⟨Convert.typeName (tyNum t), L.ty⟩)
      (some ⟨[⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)), L.p0⟩,
        ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t)), L.p1⟩],
        [Convert.numType (.int t)]⟩)
      typed [kattr name L.attrVal L.attrSpan] none = .ok (kfnLowered i ⟨t, c⟩ name) := by
  unfold Lower.lowerFuncWith
  simp only [Option.map_some, Option.getD_some]
  have h0 := hcode
  simp only [Fragment.lowerEntry] at h0
  simp only [Option.map_none, Option.toList_none, List.foldl_cons, List.foldl_nil,
    Fragment.lowerParam] at h0 ⊢
  rw [h0]
  simp only [bind, Except.bind, pure, Except.pure, Lower.index, hremap, funcType_k,
    KTreesLowerPrefix.exports_kfnAt, compilationPriority_kattr, hcs, hst]
  rfl

/-- The driver's remap is the identity. -/
theorem remap_kFieldCtxAt (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)
    (n : String) : (kFieldCtxAt fs T0 T1 Ls).info.remap n = n := by
  show ({ Lower.Reuse.top (ktreesAstAt fs T0 T1 Ls) (Lower.Reuse.sigsOf (ktreesAstAt fs T0 T1 Ls))
    with visibleSigs := none } : Lower.Reuse).remap n = n
  rw [KTreesLowerDriver.sigsOf_at]
  exact KTreesLowerDriver.remap_at fs T0 T1 Ls none n

/-- **`KFnLowers` from its two halves**:
* the elaboration result `hel`, in the driver's environment and configuration;
* the typed-body lowering result `hcode`, from the production entry state, whose code flattens
  to `c.tcode` with no allocated local (`hcs`, `hst`).

The remap must be the identity (`hremap`), as it is for `kFieldCtxAt` (`remap_kFieldCtxAt`). -/
theorem kFnLowers_of (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (t : Silmaril.Wasm.IntType)
    (c : KTree t) (name : String) (L : KFnLocs) (hremap : ∀ n, C.info.remap n = n)
    (typed : List TypedInstr) (store : Elab.Store) (cs : List (List Target.TInstr))
    (st : Lower.LState)
    (hel : Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t))]
        [Convert.numType (.int t)] L.body L.field none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith C.lanes)).run
      ⟨store, { C.info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none
        [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)), L.p0⟩,
         ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t)), L.p1⟩]) = .ok (cs, st))
    (hcs : cs.flatten = c.tcode) (hst : st.allocated = []) :
    KFnLowers C E i ⟨t, c⟩ name L := by
  unfold KFnLowers
  refine ⟨typed, store, hel, ?_⟩
  exact lowerFuncWith_kfnAt C.lanes store { C.info with sideRemap := fun _ _ => none } hremap i t c
    name L typed cs st hcode hcs hst

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc
