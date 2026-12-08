module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElabFunc
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms

@[expose] public section

/-! # Proofs: production `elabFuncWith` on the all-`i32` top-level `if` body -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteElabFunc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElabFunc

/-- The `if` node `if ic => T { ia } else { ib }`. -/
abbrev iteNode (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints) : Instr Loc :=
  .mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info hints

/-- Its typed node, with the condition numbered from `c0`. -/
abbrev iteTyped (c a b : BTree) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
    (c0 : Nat) : TypedInstr :=
  .mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ (c.typedAt ic c0)
      ⟨[a.typedAt ia (c0 + c.cells + 1)], tl⟩
      (some ⟨[b.typedAt ib (c0 + c.cells + 1 + a.cells)], el⟩))
    (annot #[c0 + c.cells] info) hints

theorem holeEvents_ite {c : BTree} {ic : Instr Loc} (hc : BTree.Shaped .i32 c ic) (ia ib : Instr Loc)
    (tl el info : Loc) (hints : Hints) :
    (holeEvents (iteNode ic ia ib tl el info hints)).filter (·.1) = [] := by
  rw [holeEvents_eq]
  simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
    BTree.holeEvents_shaped hc]

/-- The function body's `seqWith` on the `if`, at production `dispatchFuel`: the `if` is the
trailing statement, so it is checked (`elabCheckedAt_ite` via `elab_ite_bTree`). -/
theorem seqWith_ite (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {c a b : BTree} {ic ia ib : Instr Loc} (hc : BTree.Shaped .i32 c ic)
    (ha : BTree.Shaped .i32 a ia) (hb : BTree.Shaped .i32 b ib) (tl el info : Loc) (hints : Hints)
    (hd : iDepth c a b ≤ 99998) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith (configWith fr cd)) [iteNode ic ia ib tl el info hints]
        (some (⟨Convert.numType (.int .i32), none⟩, elabCheckedWith (configWith fr cd)))).run
          env).run s =
        .ok (([iteTyped c a b ic ia ib tl el info hints s.store.nodes.size],
            #[s.store.nodes.size + c.cells], true),
          { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hs' : LocalsTyped { s with reachable := true, holes := [], blockArgs := #[] }
      ⟨Convert.numType (.int .i32), none⟩ := fun k => hs k
  obtain ⟨st', -, hE, hsz, hinv, hag⟩ := elab_ite_bTree fr cd env hc ha hb tl el info hints 99998
    (by unfold iDepth at hd; omega)
    { s with reachable := true, holes := [], blockArgs := #[] } hs' hds rfl rfl
  have hW : elabWith (configWith fr cd) = elabAt (configWith fr cd) (99999 + 1) := rfl
  have hC : elabCheckedWith (configWith fr cd) = elabCheckedAt (configWith fr cd) (99998 + 2) :=
    rfl
  rw [hW, hC]
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [seqWith_single_checked _ _ _ _ env s _ _ _ (holeEvents_ite hc ia ib tl el info hints)
    rfl rfl rfl rfl hE rfl rfl rfl]
  simp only [append_filter_self]

theorem elabFuncWithBody_ite (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {c a b : BTree} {ic ia ib : Instr Loc} (hc : BTree.Shaped .i32 c ic)
    (ha : BTree.Shaped .i32 a ia) (hb : BTree.Shaped .i32 b ib) (tl el info : Loc) (hints : Hints)
    (hd : iDepth c a b ≤ 99998) (loc : Loc) (r : Cell) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int .i32), none⟩) :
    ∃ s', ((elabFuncWithBody (configWith fr cd) [Convert.numType (.int .i32)]
        [iteNode ic ia ib tl el info hints] loc none #[r]).run env).run s =
      .ok ([iteTyped c a b ic ia ib tl el info hints s.store.nodes.size], s') ∧
      s'.store.nodes.size = s.store.nodes.size + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv s'.store s.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < s.store.nodes.size → s'.store.nodes[j]? = s.store.nodes[j]? := by
  have hT : (⟨Convert.numType (.int .i32), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int .i32), none⟩ : IValType).typ = .i64 := by
    simp [Convert.numType]
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  have hsL : LocalsTyped { s with labels := L :: s.labels } ⟨Convert.numType (.int .i32), none⟩ :=
    fun k => hs k
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_ite fr cd env hc ha hb tl el info hints hd
    { s with labels := L :: s.labels } hsL hds
  simp only at hsz hinv hag
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := resolveValType_int loc .i32 env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run,
    StateT.run]
  rw [hseq]
  have hret : ∀ b',
      retagLastBlock [iteTyped c a b ic ia ib tl el info hints s.store.nodes.size]
        #[s.store.nodes.size + c.cells] b' #[r] = false := by
    intro b'; simp [retagLastBlock, divergentInferredBlock, iteTyped, Instr.info, annot]
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype ⟨Convert.numType (.int .i32), none⟩ := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hv : st'.get (s.store.nodes.size + c.cells) = .valtype ⟨Convert.numType (.int .i32), none⟩ :=
    (find_bounds st' _ _ hinv _ (by omega) (by omega)).2.2
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := checkValues_one (hooksOf (configWith fr cd) (elabWith (configWith fr cd))
    (elabCheckedWith (configWith fr cd))) loc (s.store.nodes.size + c.cells) r env
    { s with store := st', labels := s.labels, seqUninit := s.uninit, reachable := true,
             blockArgs := #[] }
    _ hT hr' hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hag⟩

theorem elabFuncWith_ite (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    {c a b : BTree} {ic ia ib : Instr Loc} (hc : BTree.Shaped .i32 c ic)
    (ha : BTree.Shaped .i32 a ia) (hb : BTree.Shaped .i32 b ib) (tl el info : Loc) (hints : Hints)
    (hd : iDepth c a b ≤ 99998) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [iteNode ic ia ib tl el info hints] loc none) =
        .ok ([iteTyped c a b ic ia ib tl el info hints 3], st) ∧
      st.nodes.size = 3 + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int .i32), none⟩)) := by
  have hres := fun l s => resolveValType_int l .i32 fenv s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [Elab.run, elabFuncWith, withScope, List.forIn_cons, List.forIn_nil, List.mapM_cons,
    List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hres, fresh, bindLocal, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, Store.make]
  simp only [Array.size_push, Array.size_empty, Nat.zero_add, Nat.reduceAdd]
  let v : InferredType := .valtype ⟨Convert.numType (.int .i32), none⟩
  let S0 : State :=
    { store := { nodes := ((#[].push (Node.root v)).push (Node.root v)).push (Node.root v) },
      locals := [(x1.desc,
                    { cell := 1, decl := x1.loc }),
                 (x0.desc,
                    { cell := 0, decl := x0.loc })],
      returns := #[2] }
  have hget : ∀ i : Nat, i < 3 → S0.store.get i = v := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hS : LocalsTyped S0 ⟨Convert.numType (.int .i32), none⟩ := by
    intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · exact ⟨⟨0, x0.loc⟩,
        by simp [S0, hx0, hx1, localName_zero, localName_one]; rfl,
        hget 0 (by decide), by simp [S0]⟩
    · exact ⟨⟨1, x1.loc⟩,
        by simp [S0, hx0, hx1, localName_zero, localName_one],
        hget 1 (by decide), by simp [S0]⟩
    · omega
  have hD : StoreDesc S0.store := by
    intro c d h
    have hc := lt_of_getElem?_some h
    simp only [S0, Array.size_push, Array.size_empty] at hc
    rcases c with _ | _ | _ | c
    · simp [S0] at h
    · simp [S0] at h
    · simp [S0] at h
    · exact absurd hc (Nat.not_lt.mpr (Nat.le_add_left 3 c))
  obtain ⟨s', hbody, hsz, hinv, hag⟩ :=
    elabFuncWithBody_ite fr cd fenv hc ha hb tl el info hints hd loc 2 S0 hS hD (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  have h3 : S0.store.nodes.size = 3 := rfl
  rw [hbody]
  refine ⟨_, rfl, by rw [hsz, h3], h3 ▸ hinv, fun j hj => ?_⟩
  rw [hag j (by rw [h3]; exact hj)]
  rcases j with _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 3 j))


/-- An instruction equal to `iWax c a b` up to locations is an `if` node whose condition and
branches equal the trees' Wax up to locations. -/
theorem iteNode_of_reloc (l : Loc) (c a b : BTree) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l (iWax c a b)) :
    ∃ ic ia ib tl el info hints, i = iteNode ic ia ib tl el info hints ∧
      relocInstr l ic = relocInstr l (c.wax .i32) ∧ relocInstr l ia = relocInstr l (a.wax .i32) ∧
      relocInstr l ib = relocInstr l (b.wax .i32) := by
  obtain ⟨d, info, hints⟩ := i
  simp only [iWax, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, Instr.mk.injEq] at h
  obtain ⟨hd, -, hh⟩ := h
  cases d <;> simp only [relocDesc, reduceCtorEq] at hd
  rename_i lab bt ic th el
  simp only [InstrDesc.if_.injEq] at hd
  obtain ⟨hlab, hbt, hic, hth, hel⟩ := hd
  have hlab' : lab = none := by cases lab <;> simp_all
  subst hlab'
  have hbt' : bt = ⟨[], [Convert.numType (.int .i32)]⟩ :=
    ConstReloc.funcType_inv (Or.inl rfl) (hbt.trans rfl)
  subst hbt'
  obtain ⟨ys, tl⟩ := th
  simp only [relocBlock, Convert.L, Located.noLoc, Located.mk.injEq, and_true] at hth
  cases el with
  | none => simp [relocOptBlock] at hel
  | some e =>
  obtain ⟨zs, el⟩ := e
  simp only [relocOptBlock, relocBlock, Convert.L, Located.noLoc, Option.some.injEq,
    Located.mk.injEq, and_true] at hel
  rcases ys with _ | ⟨ia, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hth
  rcases zs with _ | ⟨ib, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hel
  exact ⟨ic, ia, ib, tl, el, info, hints, rfl, hic, hth, hel⟩

/-- **Up to locations**: a body statement equal to `iWax c a b` up to locations. -/
theorem elabFuncWith_ite_of_reloc (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (c a b : BTree) (hr : iNoRot c a b = true) (hd : iDepth c a b ≤ 99998)
    (loc l : Loc) (i : Instr Loc) (hi : relocInstr l i = relocInstr l (iWax c a b))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ ic ia ib tl el info hints st, i = iteNode ic ia ib tl el info hints ∧
      Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [i] loc none) =
        .ok ([iteTyped c a b ic ia ib tl el info hints 3], st) ∧
      st.nodes.size = 3 + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int .i32), none⟩)) := by
  obtain ⟨ic, ia, ib, tl, el, info, hints, rfl, hic, hia, hib⟩ := iteNode_of_reloc l c a b i hi
  simp only [iNoRot, Bool.and_eq_true] at hr
  obtain ⟨⟨hrc, hra⟩, hrb⟩ := hr
  obtain ⟨st, h1, h2, h3, h4⟩ := elabFuncWith_ite fr cd fenv
    (BTree.shaped_of_reloc l .i32 c hrc ic hic) (BTree.shaped_of_reloc l .i32 a hra ia hia)
    (BTree.shaped_of_reloc l .i32 b hrb ib hib) tl el info hints hd loc x0 x1 hx0 hx1
  exact ⟨ic, ia, ib, tl, el, info, hints, st, rfl, h1, h2, h3, h4⟩

/-- A body list relocation-equal to `[iWax c a b]` is one statement relocation-equal to it. -/
theorem single_of_relocs (l : Loc) (c a b : BTree) (bs : List (Instr Loc))
    (h : relocInstrs l bs = relocInstrs l [iWax c a b]) :
    ∃ i, bs = [i] ∧ relocInstr l i = relocInstr l (iWax c a b) := by
  rcases bs with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at h
  exact ⟨i, rfl, h⟩

/-- **The `SameUpToLoc` driver input**: a module equal to `boundModuleAst .i32 [iWax c a b]` up to
locations is the located shell around one body statement equal to `iWax c a b` up to locations. -/
theorem located_of_sameUpToLoc (c a b : BTree) (p : Module Loc)
    (h : SameUpToLoc p (boundModuleAst .i32 [iWax c a b])) :
    ∃ ls i, p = boundModuleAstAt .i32 ls [i] ∧
      relocInstr ⟨0, 0⟩ i = relocInstr ⟨0, 0⟩ (iWax c a b) := by
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff .i32 _ p).mp h
  obtain ⟨i, rfl, hi⟩ := single_of_relocs _ c a b bs hbs
  exact ⟨ls, i, rfl, hi⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteElabFunc
