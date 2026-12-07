module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: production `elabFuncWith` on rotation-free `BTree` bodies

See `Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabFunc.Thms` for the statements. The proofs
follow the operator-tree function entry (`OpTreeElabEntry`):
* `seqWith_bTree`: one `seqWith` step at `dispatchFuel` (`elabWith`/`elabCheckedWith` are
  `elabAt`/`elabCheckedAt` at `99999 + 1` by `rfl`), using #9452's `elab_bTree`;
* `elabFuncWithBody_bTree`: the label push and pop, no retag (the statement has a value cell, so
  `divergentInferredBlock` fails), the stack size, and `checkValues` against the result cell;
* `elabFuncWith_bTree`: `Elab.run` of the setup (parameters `x_0, x_1` and the result in cells
  0, 1, 2, all `T`), then the body. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElabFunc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveValType_int (loc : Loc) (t : Silmaril.Wasm.IntType) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int t))).run env).run s =
      .ok (⟨Convert.numType (.int t), none⟩, s) := by
  cases t <;>
  simp [resolveValType, resolveValType.go, Convert.numType, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run]

theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem append_filter_self (l : List Cell) : l ++ l.filter (· ∉ l) = l := by
  have : l.filter (fun x => decide (x ∉ l)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hx]
  simp [this]

theorem checkValues_one (h : Hooks) (loc : Loc) (v r : Cell) (env : ModuleEnv) (s : State)
    (T : IValType) (hT : T.typ = .i32 ∨ T.typ = .i64)
    (hr : s.store.get r = .valtype T) (hv : s.store.get v = .valtype T) :
    ((checkValues h loc #[v] #[r]).run env).run s = .ok ((), s) := by
  rcases T with ⟨vt, al⟩
  simp only at hT
  rcases hT with rfl | rfl <;>
  simp [checkValues, checkWith, check, getT, hr, hv, forIn, ForIn.forIn,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

theorem classify_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : classifyTrailing i.desc = e.isBlk := by
  cases h <;> rfl

theorem holeEvents_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (hsh : BTree.Shaped t e i) : (holeEvents i).filter (·.1) = [] := by
  induction hsh with
  | «local» k x info hints hx =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      iha, ihb]
  | blk e ie bl info hints he ih =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]

/-- The function body's `seqWith` on a shaped tree, at production `dispatchFuel`: trailing type
`T` with `elabCheckedWith`. A bare block is the trailing statement and is checked
(`seqWith_single_checked`), anything else is synthesized (`seqWith_single`). -/
theorem seqWith_bTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i)
    (hd : e.depth ≤ 99999) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith (configWith fr cd)) [i]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedWith (configWith fr cd)))).run
          env).run s =
        .ok (([e.typedAt i s.store.nodes.size], #[e.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + e.cells ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hs' : LocalsTyped { s with reachable := true, holes := [], blockArgs := #[] }
      ⟨Convert.numType (.int t), none⟩ := fun k => hs k
  obtain ⟨st', su, hE, hEc, hsz, hinv, hag⟩ := elab_bTree fr cd env t hsh 99999 hd
    { s with reachable := true, holes := [], blockArgs := #[] } hs' hds rfl rfl
  have hW : elabWith (configWith fr cd) = elabAt (configWith fr cd) (99999 + 1) := rfl
  have hC : elabCheckedWith (configWith fr cd) = elabCheckedAt (configWith fr cd) (99999 + 1) :=
    rfl
  rw [hW, hC]
  have hh := holeEvents_shaped hsh
  have hcl := classify_shaped hsh
  have hargs : statementArgs 0 i.desc = 0 := by cases hsh <;> rfl
  have hpoly : stackPolymorphic i.desc = false := by cases hsh <;> rfl
  have hinl : inlineStatement i.desc = false := by cases hsh <;> rfl
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rcases Bool.eq_false_or_eq_true e.isBlk with hk | hk
  · rw [seqWith_single_checked _ i _ _ env s _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl
      (hEc hk) (BTree.typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]
  · rw [seqWith_single _ i _ env s _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
      (BTree.typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]

theorem elabFuncWithBody_bTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i)
    (hd : e.depth ≤ 99999) (loc : Loc) (r : Cell) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ s', ((elabFuncWithBody (configWith fr cd) [Convert.numType (.int t)] [i] loc none
        #[r]).run env).run s =
      .ok ([e.typedAt i s.store.nodes.size], s') ∧
      s'.store.nodes.size = s.store.nodes.size + e.cells ∧
      StoreInv s'.store s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → s'.store.nodes[j]? = s.store.nodes[j]? := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 := by
    cases t <;> simp [Convert.numType]
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  have hsL : LocalsTyped { s with labels := L :: s.labels } ⟨Convert.numType (.int t), none⟩ :=
    fun k => hs k
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_bTree fr cd env t hsh hd
    { s with labels := L :: s.labels } hsL hds
  simp only at hsz hinv hag
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := resolveValType_int loc t env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run,
    StateT.run]
  rw [hseq]
  have hret : ∀ b,
      retagLastBlock [e.typedAt i s.store.nodes.size] #[e.cell s.store.nodes.size] b #[r]
      = false := by
    intro b; simp [retagLastBlock, divergentInferredBlock, BTree.typedAt_cells hsh]
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype ⟨Convert.numType (.int t), none⟩ := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hv := BTree.get_cell e st' s.store.nodes.size _ hinv hsz
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := checkValues_one (hooksOf (configWith fr cd) (elabWith (configWith fr cd))
    (elabCheckedWith (configWith fr cd))) loc (e.cell s.store.nodes.size) r env
    { s with store := st', labels := s.labels, seqUninit := s.uninit, reachable := true,
             blockArgs := #[] }
    _ hT hr' hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hag⟩

theorem elabFuncWith_bTree (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i)
    (hd : e.depth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) := by
  have hres := fun l s => resolveValType_int l t fenv s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [Elab.run, elabFuncWith, withScope, List.forIn_cons, List.forIn_nil, List.mapM_cons,
    List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hres, fresh, bindLocal, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, Store.make]
  simp only [Array.size_push, Array.size_empty, Nat.zero_add, Nat.reduceAdd]
  let v : InferredType := .valtype ⟨Convert.numType (.int t), none⟩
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
  have hS : LocalsTyped S0 ⟨Convert.numType (.int t), none⟩ := by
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
    elabFuncWithBody_bTree fr cd fenv t hsh hd loc 2 S0 hS hD (hget 2 (by decide))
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

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElabFunc
