module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms

@[expose] public section

/-! # Proofs: the I4 driver adapter for the all-`i32` `if` model

* `out_one`: under the identity `remap` (`remap_bound`), the located driver's output with body
  `code` and no locals is `oneFuncLowered .i32 code`. So with `iteTopTcode` it is `itLowered`.
* `hrefs_it`, `hfun_it`: `iteTopTcode` has no type references and no `ref.func`, at any
  pre-order position.
* `hints_of_reloc`: hints that relocate to the empty hints are empty.
* `lowerIT_of_typed`: `Task.lowerIT` from the I3 typed-lowering contract `IteLowTyped` and the
  shared bound. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteLowerAtP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem preorder_append {R : Target.Spelling} : ∀ a b : List (Target.Instr R),
    Target.preorderList (a ++ b) = Target.preorderList a ++ Target.preorderList b
  | [], b => rfl
  | i :: a, b => by simp [Target.preorderList, preorder_append a b]

/-- Every pre-order instruction of a tree's code is a `local.get`, an operator, or an
unlabelled value-typed block. -/
theorem mem_preorder_bt (t : Silmaril.Wasm.IntType) : ∀ (e : BTree),
    ∀ i ∈ Target.preorderList (btTcode t e),
      (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨
        (∃ b, i = .block none (some (.valType (tval t))) b)
  | .local k, i, h => by
    simp [btTcode, Target.preorderList, Target.Instr.preorder] at h; exact Or.inl ⟨_, h⟩
  | .bin o a b, i, h => by
    simp only [btTcode, preorder_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact mem_preorder_bt t a i h
    · exact mem_preorder_bt t b i h
    · simp [Target.preorderList, Target.Instr.preorder] at h; exact Or.inr (Or.inl ⟨_, h⟩)
  | .blk e, i, h => by
    simp only [btTcode, Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr (Or.inr ⟨_, h⟩)
    · exact mem_preorder_bt t e i h

/-- Every pre-order instruction of the `if` model's code is one of the tree forms, or the one
unlabelled value-typed `if`. -/
theorem mem_preorder_it (c a b : BTree) :
    ∀ i ∈ Target.preorderList (iteTopTcode .i32 c a b),
      (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨
        (∃ bb, i = .block none (some (.valType (tval .i32))) bb) ∨
        (∃ th el, i = .if none (some (.valType (tval .i32))) th el) := by
  intro i hi
  simp only [iteTopTcode, preorder_append, List.mem_append, valIf, Target.preorderList,
    Target.Instr.preorder, List.append_nil, List.mem_cons] at hi
  rcases hi with hi | hi | hi | hi
  · rcases mem_preorder_bt .i32 c i hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, hi⟩))
  · rcases mem_preorder_bt .i32 a i hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases mem_preorder_bt .i32 b i hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

theorem hrefs_it (c a b : BTree) :
    ∀ i ∈ Target.preorderList (iteTopTcode .i32 c a b), Lower.typeRefs i = [] := by
  intro i hi
  rcases mem_preorder_it c a b i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bb, rfl⟩ | ⟨th, el, rfl⟩ <;> rfl

theorem hfun_it (c a b : BTree) :
    Lower.refFuncs (Target.preorderList (iteTopTcode .i32 c a b)) = [] := by
  unfold Lower.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_preorder_it c a b i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bb, rfl⟩ | ⟨th, el, rfl⟩ <;> rfl

theorem out_one (ws : List (Instr Loc)) (code : List Target.TInstr) :
    ({ name := none, fields := [boundTypesField .i32 (boundFieldCtx .i32 ws).info.remap,
        boundFuncOut .i32 (boundFieldCtx .i32 ws).info.remap [] code] } : Target.Text.Module) =
      oneFuncLowered .i32 code := by
  have hid : (boundFieldCtx .i32 ws).info.remap = id := funext (remap_bound .i32 ws)
  rw [hid]
  simp [boundTypesField, boundFuncOut, oneFuncLowered, typesField, funcTypeUse, Lower.recType,
    Lower.index, Lower.funcType, treeSign, boundTypeT0, Convert.L, Located.noLoc, Convert.ident,
    funcName_zero, typeName_zero, Lower.subType, Lower.valType, Convert.numType, tval]
  rfl

theorem hints_of_reloc (l : Loc) (h : Hints) (hr : relocHints l h = relocHints l {}) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  simp [relocHints] at hr
  obtain ⟨hb, hf, ht⟩ := hr
  subst hb; subst hf; subst ht
  rfl

/-! ## Toward I3's statement shape (87f27c86): `LowTyped` witnesses and the entry state -/

/-- **`LowTyped` for the three subtrees of I2's typed node**, from the I2 store shape, through the
merged bridge `BTree.lowTyped_typedAt`. -/
theorem lowTyped_parts (c a b : BTree) (st : Elab.Store) (info : TypeInfo) {ic ia ib : Instr Loc}
    (hinv : StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩)
    (hsz : st.nodes.size = 3 + (c.cells + 1 + a.cells + b.cells))
    (hsc : BTree.Shaped .i32 c ic) (hsa : BTree.Shaped .i32 a ia) (hsb : BTree.Shaped .i32 b ib)
    (hnc : c.NoHints ic) (hna : a.NoHints ia) (hnb : b.NoHints ib) :
    BTree.LowTyped ⟨st, info⟩ .i32 c (c.typedAt ic 3) ∧
      BTree.LowTyped ⟨st, info⟩ .i32 a (a.typedAt ia (3 + c.cells + 1)) ∧
      BTree.LowTyped ⟨st, info⟩ .i32 b (b.typedAt ib (3 + c.cells + 1 + a.cells)) :=
  ⟨BTree.lowTyped_typedAt ⟨st, info⟩ .i32 3 hinv hsc hnc 3 (le_refl _) (by simp only [hsz]; omega),
    BTree.lowTyped_typedAt ⟨st, info⟩ .i32 3 hinv hsa hna _ (by omega) (by simp only [hsz]; omega),
    BTree.lowTyped_typedAt ⟨st, info⟩ .i32 3 hinv hsb hnb _ (by omega) (by simp only [hsz]; omega)⟩

/-- The production function-entry lowering state has no return label. -/
theorem entry_retLabel : (Fragment.lowerEntry none (treeSign .i32).params).retLabel = none := rfl

/-- The shared bound is I3's `max depth + 3 ≤ N` at production fuel. -/
theorem fuel_iDepth (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) :
    max c.depth (max a.depth b.depth) + 3 ≤ Lower.dispatchFuel := by
  unfold iDepth at hd; omega

/-- **From I3's statement shape to the driver contract**: the `LowTyped` conversion
(`lowTyped_parts`) and the `lowerWith` packaging (`lowerWith = lowerAt dispatchFuel`, with
`fuel_iDepth`). -/
theorem iteLowTyped_of_lowAt (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (h : IteLowAt c a b) : IteLowTyped c a b := by
  intro L info st ic ia ib tl el linfo lst hsc hsa hsb hnc hna hnb hinv hsz hloc hret
  obtain ⟨hc, ha, hb⟩ := lowTyped_parts c a b st info hinv hsz hsc hsa hsb hnc hna hnb
  exact h L ⟨st, info⟩ _ _ _ tl el _ lst Lower.dispatchFuel hc ha hb hloc hret
    (fuel_iDepth c a b hd)

/-- **The driver adapter for every tree triple**, rotations included: the subtrees' shapes come
from `BTree.shaped_of_reloc_all` (#9533), and elaboration is #9534's located
`IteElabFunc.elabFuncWith_ite`, which takes shaped subtrees with no `iNoRot`. -/
theorem lowerIT_of_typed_all (c a b : BTree) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hI3 : IteLowTyped c a b) : Task.lowerIT c a b := by
  have hd' : iDepth c a b ≤ 99998 := by unfold Lower.dispatchFuel at hd; omega
  intro p hp
  rw [ast_i] at hp
  obtain ⟨ls, i, rfl, hi⟩ := IteElabFunc.located_of_sameUpToLoc c a b p hp
  obtain ⟨ic, ia, ib, tl, el, info, hints, rfl, hc, ha, hb⟩ :=
    IteElabFunc.iteNode_of_reloc ⟨0, 0⟩ c a b _ hi
  have hh : hints = {} := by
    have := congrArg Instr.hints hi
    simp only [relocInstr, iWax, Convert.mk, Instr.noLoc, Instr.ofDesc, Instr.hints] at this
    exact hints_of_reloc ⟨0, 0⟩ hints this
  subst hh
  have hsc := BTree.shaped_of_reloc_all ⟨0, 0⟩ .i32 c ic hc
  have hsa := BTree.shaped_of_reloc_all ⟨0, 0⟩ .i32 a ia ha
  have hsb := BTree.shaped_of_reloc_all ⟨0, 0⟩ .i32 b ib hb
  obtain ⟨st, hrun, hsz, hinv, -⟩ :=
    IteElabFunc.elabFuncWith_ite (Lower.funcRefsOf (boundModuleAstAt .i32 ls
      [IteElabFunc.iteNode ic ia ib tl el info {}]) false) false
      { boundEnvAt .i32 ls with globals := [] } hsc hsa hsb tl el info {} hd' ls.fnField
      ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
  have hlow := hI3 (boundL .i32)
    { (boundFieldCtxAt .i32 ls [IteElabFunc.iteNode ic ia ib tl el info {}]).info with
      sideRemap := fun _ _ => none }
    st ic ia ib tl el info (Fragment.lowerEntry none (treeSign .i32).params) hsc hsa hsb
    (BTree.noHints_of_reloc ⟨0, 0⟩ hsc hc) (BTree.noHints_of_reloc ⟨0, 0⟩ hsa ha)
    (BTree.noHints_of_reloc ⟨0, 0⟩ hsb hb) hinv hsz (lowerEntry_treeSign_lookup .i32) rfl
  have hcode : (([IteElabFunc.iteTyped c a b ic ia ib tl el info {} 3].mapM
      (Lower.lowerWith (boundFieldCtxAt .i32 ls [IteElabFunc.iteNode ic ia ib tl el info {}]).lanes)).run
      ⟨st, { (boundFieldCtxAt .i32 ls [IteElabFunc.iteNode ic ia ib tl el info {}]).info with
        sideRemap := fun _ _ => none }⟩).run (Fragment.lowerEntry none (treeSign .i32).params) =
      .ok ([iteTopTcode .i32 c a b], Fragment.lowerEntry none (treeSign .i32).params) := by
    rw [lanes_boundFieldCtxAt]
    simp only [ReaderT.run, StateT.run] at hlow
    simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
      Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, hlow]
  have ha0 : (Fragment.lowerEntry none (treeSign .i32).params).allocated = [] := rfl
  have h := lowerModule_boundModuleAstAt_of .i32 ls [IteElabFunc.iteNode ic ia ib tl el info {}] _
    st [iteTopTcode .i32 c a b] (Fragment.lowerEntry none (treeSign .i32).params) hrun hcode
    (by simpa using hrefs_it c a b) (by rw [ha0]; simp) (by simpa using hfun_it c a b)
  rw [h, remap_boundFieldCtxAt .i32 ls _ [iWax c a b], ha0]
  simpa [itLowered] using out_one [iWax c a b] (iteTopTcode .i32 c a b)

/-- The earlier statement under `iNoRot`; a corollary of `lowerIT_of_typed_all`. -/
theorem lowerIT_of_typed (c a b : BTree) (_hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) (hI3 : IteLowTyped c a b) :
    Task.lowerIT c a b :=
  lowerIT_of_typed_all c a b hd hI3

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteLowerAtP
