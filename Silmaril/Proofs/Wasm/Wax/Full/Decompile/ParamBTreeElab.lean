module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

/-! # Proofs: production elaboration of rotation-free `BTree` instructions

See `Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms` for the statements. `elab_shaped` is
by induction on `BTree.Shaped`:
* **leaf**: `elabAt_get_local` makes one fresh cell (`inv_make`);
* **operator**: the operands in order. Their store regions are adjacent, so `inv_widen` joins them.
  Their value cells' roots are ordered (`find_bounds`). An `IntCheckOp` operator merges them
  (`elabAt_binOp_int`, `merge_inv`); `+`, `-` and `*` leave both (`elabAt_binOp_num`);
* **block**: the induction hypothesis runs on the state after the result cell and the label are
  pushed. One `seqWith` step follows:
  * in synthesis position: `seqWith_single`, or `seqWith_single_checked` with the hypothesis's
    check-position half when the body is itself a block;
  * in check position: `seqWith_single`, or `seqWith_single_none` for a nested block, which
    synthesizes.

  Then #9445's `elabAt_block` / `elabCheckedAt_block`. `block_state` folds the state the block
  leaves back to the entry state with the new store, using `reachable = true` and
  `blockArgs = #[]`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem append_filter_self (l : List Cell) : l ++ l.filter (· ∉ l) = l := by
  simp

theorem cell_range (e : BTree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.cells := by
  induction e generalizing c with
  | «local» k => simp [BTree.cell, BTree.cells]
  | bin o a b iha ihb =>
    have := iha c
    simp only [BTree.cell, BTree.cells]; omega
  | blk e ih => simp [BTree.cell, BTree.cells]

theorem typedAt_cells {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) (c : Nat) : (e.typedAt i c).info.cells = #[e.cell c] := by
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
  | rot o a b m finfo fhints ia ib info hints hop hm ha hb iha ihb =>
    rw [holeEvents_eq]
    simp only [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.cons_append,
      List.nil_append, List.flatMap_cons, List.flatMap_nil]
    rw [holeEvents_eq (.mk (.structGet ia m) finfo fhints)]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      iha, ihb]
  | blk e ie bl info hints he ih =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]

theorem classify_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : classifyTrailing i.desc = e.isBlk := by
  cases h <;> rfl

theorem nested_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : Control.nestedBlock i.desc = e.isBlk := by
  cases h <;> rfl

theorem statementArgs_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : statementArgs 0 i.desc = 0 := by
  cases h <;> rfl

theorem stackPolymorphic_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : stackPolymorphic i.desc = false := by
  cases h <;> rfl

theorem inlineStatement_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : inlineStatement i.desc = false := by
  cases h <;> rfl

/-- One `seqWith` step on a single statement with **no** trailing type: the statement is
elaborated by `recur`, whatever `classifyTrailing` says. -/
theorem seqWith_single_none (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
    (env : ModuleEnv) (s s' : State) (j' : TypedInstr) (c : Cell)
    (hh : (holeEvents j).filter (·.1) = []) (hargs : statementArgs 0 j.desc = 0)
    (hpoly : stackPolymorphic j.desc = false) (hinl : inlineStatement j.desc = false)
    (hj : ((recur j).run env).run { s with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', s'))
    (hcells : j'.info.cells = #[c]) (hholes : s'.holes = []) (hba : s'.blockArgs = #[]) :
    ((seqWith recur [j] none).run env).run s =
      .ok (([j'], #[c], true),
        { s' with holes := s.holes, blockArgs := #[], locals := s.locals, seqUninit := s'.uninit,
                  uninit := s.uninit ++ s'.uninit.filter (· ∉ s.uninit) }) := by
  have hc : countHoles j = 0 := by simp [countHoles, hh]
  simp only [seqWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil]
  have hlocs : List.filterMap (fun x : Bool × Loc => if x.1 = true then some x.2 else none)
      (holeEvents j) = [] := by
    rw [List.filterMap_eq_nil_iff]; intro x hx
    have : x.1 = false := by
      by_cases h : x.1 = true
      · have : x ∈ (holeEvents j).filter (·.1) := List.mem_filter.2 ⟨hx, by simp [h]⟩
        rw [hh] at this; cases this
      · simpa using h
    simp [this]
  simp only [hc, hlocs, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, Array.size_empty,
    hargs, List.zip_nil_right]
  simp only [ReaderT.run, StateT.run] at hj
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
    StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    ReaderT.run, StateT.run, Bool.not_false, hinl, Bool.false_eq_true, ↓reduceIte]
  simp only [hj, hholes, List.isEmpty_nil, ↓reduceIte, stackAfter, hpoly,
    hinl, Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    hcells, Array.empty_append, ReaderT.bind]
  simp only [bind, StateT.bind, StateT.get, Except.bind, hba, Array.isEmpty_empty, ↓reduceIte,
    ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, pure]
  rfl

/-- The state a block leaves (`elabAt_block`), from a reachable state with no pending block
arguments, is the entry state with the new store and `seqUninit` reset. -/
theorem block_state (s : State) (hr : s.reachable = true) (hb : s.blockArgs = #[])
    (st1 st' : Store) (L : LabelInfo) (su : List Cell) :
    ({ ({ ({ ({ s with store := st1, labels := L :: s.labels } : State) with
              reachable := true, holes := [], blockArgs := #[] } : State) with
            store := st', seqUninit := su } : State) with
        holes := s.holes, blockArgs := #[], locals := s.locals, seqUninit := s.uninit,
        uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit),
        labels := s.labels, reachable := true } : State) =
      { s with store := st', seqUninit := s.uninit } := by
  cases s
  simp only at hr hb
  subst hr hb
  simp

/-- **The `BTree` induction.** For a shaped tree `i` (`BTree.Shaped t e i`) of depth at most
`n`, from a state whose parameters are typed `T`, whose store links point down, that is
reachable and has no pending block arguments, production `elabAt` at `n + 1` builds
`e.typedAt i c` (`c` the store size). The new cells `c … c + e.cells - 1` are all `T`
(`StoreInv`), the cells below `c` are unchanged, and only the store and `seqUninit` change. A
block is also elaborated by `elabCheckedAt` at `n + 1` against `T`, to the same result. -/
theorem elab_shaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s ⟨Convert.numType (.int t), none⟩ →
      StoreDesc s.store → s.reachable = true → s.blockArgs = #[] →
      ∃ st' su,
        ((elabAt (configWith fr cd) (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st', seqUninit := su }) ∧
        (e.isBlk = true →
          ((elabCheckedAt (configWith fr cd) (n + 1) ⟨Convert.numType (.int t), none⟩ i).run
            env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st', seqUninit := su })) ∧
        st'.nodes.size = s.store.nodes.size + e.cells ∧
        StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 := by
    cases t <;> simp [Convert.numType]
  induction hsh with
  | «local» k x info hints hx =>
    intro n _ s hs hd _ _
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype _)).2, s.seqUninit, ?_, by simp [BTree.isBlk], ?_,
      inv_make _ _ hd, ?_⟩
    · rw [elabAt_get_local (configWith fr cd) n x info hints env s l _ hl hlt hu]
      rfl
    · simp [Store.make, BTree.cells]
    · intro j hj
      simp only [Store.make]
      rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    intro n hn s hs hd hr hba
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [BTree.depth] at hn; omega⟩
    simp only [BTree.depth] at hn
    obtain ⟨st1, su1, hA, -, hs1z, hi1, hag1⟩ := iha m (by omega) s hs hd hr hba
    have hs1 : LocalsTyped { s with store := st1, seqUninit := su1 } _ :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    obtain ⟨st2, su2, hB, -, hs2z, hi2, hag2⟩ := ihb m (by omega)
      { s with store := st1, seqUninit := su1 } hs1 hi1.1 hr hba
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ _ (by omega) hi1 hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cells)
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ _ hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ _ hi2 (b.cell (s.store.nodes.size + a.cells))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hca := typedAt_cells ha s.store.nodes.size
    have hcb := typedAt_cells hb (s.store.nodes.size + a.cells)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.cells)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size _ hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.cells)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have num := fun (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul) =>
      elabAt_binOp_num (configWith fr cd) (m + 1) op ia ib info hints env s _ _ _ _ _ _ _ hop hT
        hA hca hB hcb hta htb
    have int := fun (hop : IntCheckOp op.desc) =>
      elabAt_binOp_int (configWith fr cd) (m + 1) op ia ib info hints env s _ _ _ _ _ _ _ hop hT
        hA hca hB hcb hta htb
    simp only [BTree.typedAt, BTree.cells, BTree.isBlk, Bool.false_eq_true, false_implies,
      true_and]
    cases o <;> simp [Convert.intBinOp] at hop
    all_goals first
      | (refine ⟨_, su2, int ?_, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
         · rw [← hop]; trivial
         · rw [hmi.2.1]; omega)
      | exact ⟨st2, su2, num (by simp [← hop]), by omega, hi12, hagree⟩
  | rot o a b mth finfo fhints ia ib info hints hop hm ha hb iha ihb =>
    intro n hn s hs hd hr hba
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [BTree.depth] at hn; omega⟩
    simp only [BTree.depth] at hn
    obtain ⟨st1, su1, hA, -, hs1z, hi1, hag1⟩ := iha m (by omega) s hs hd hr hba
    have hs1 : LocalsTyped { s with store := st1, seqUninit := su1 } _ :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    obtain ⟨st2, su2, hB, -, hs2z, hi2, hag2⟩ := ihb m (by omega)
      { s with store := st1, seqUninit := su1 } hs1 hi1.1 hr hba
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ _ (by omega) hi1 hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cells)
    have hta1 := (find_bounds st1 _ _ hi1 (a.cell s.store.nodes.size) hra.1 (by omega)).2.2
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ _ hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ _ hi2 (b.cell (s.store.nodes.size + a.cells))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hca := typedAt_cells ha s.store.nodes.size
    have hcb := typedAt_cells hb (s.store.nodes.size + a.cells)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.cells)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size _ hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.cells)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have hm' : mth.desc = "rotl" ∨ mth.desc = "rotr" := by
      rw [hm]; unfold rotName; split <;> simp
    have hR := elabAt_rot_cfg fr cd (m + 1) ia ib mth finfo fhints info hints env s _ _ _ _ _ _ _
      hm' hT hA hca hta1 hB hcb hta htb
    refine ⟨_, su2, hR, by simp [BTree.isBlk], ?_, hmi.1,
      fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
    rw [hmi.2.1]; simp only [BTree.cells]; omega
  | blk e ie bl info hints he ihe =>
    intro n hn s hs hd hr hba
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [BTree.depth] at hn; omega⟩
    simp only [BTree.depth] at hn
    let T : IValType := ⟨Convert.numType (.int t), none⟩
    let c := s.store.nodes.size
    let st1 := (s.store.make (.valtype T)).2
    let L : LabelInfo := ⟨none, some #[c], [], false⟩
    let s1 : State := { s with store := st1, labels := L :: s.labels }
    have hsz1 : st1.nodes.size = c + 1 := by simp [st1, c, Store.make]
    have hag1 : ∀ k, k < c → st1.nodes[k]? = s.store.nodes[k]? := by
      intro k hk
      have hne : k ≠ s.store.nodes.size := Nat.ne_of_lt hk
      simp [st1, Store.make, Array.getElem?_push, hne]
    have hinv1 : StoreInv st1 c T := inv_make s.store T hd
    have hs1 : LocalsTyped { s1 with reachable := true, holes := [], blockArgs := #[] } T :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    obtain ⟨st', su, hE, hEc, hsz, hinv, hag⟩ := ihe m (by omega)
      { s1 with reachable := true, holes := [], blockArgs := #[] } hs1 hinv1.1 rfl rfl
    have hsz1' : s1.store.nodes.size = c + 1 := hsz1
    simp only [hsz1'] at hE hEc hsz hinv hag
    have hcr := cell_range e (c + 1)
    have hv : st'.get (e.cell (c + 1)) = .valtype T :=
      (find_bounds st' (c + 1) T hinv _ hcr.1 (by omega)).2.2
    have hc : st'.get c = .valtype T := by
      rw [← get_prefix st1 st' hinv1.1 c (by omega) (by omega)
        (fun k hk => (hag k (by omega)).symm)]
      exact get_make_new s.store (.valtype T)
    have hcl := classify_shaped he
    have hnb := nested_shaped he
    have hh := holeEvents_shaped he
    have hargs : statementArgs 0 ie.desc = 0 := by cases he <;> rfl
    have hpoly : stackPolymorphic ie.desc = false := by cases he <;> rfl
    have hinl : inlineStatement ie.desc = false := by cases he <;> rfl
    -- the body run in check position (`elabCheckedAt_block`): always by `elabAt`
    have hck : ((seqWith (elabAt (configWith fr cd) (m + 1)) [ie]
        (if Control.nestedBlock ie.desc then none
          else some (T, elabCheckedAt (configWith fr cd) (m + 1)))).run env).run s1 =
        .ok (([e.typedAt ie (c + 1)], #[e.cell (c + 1)], true),
          { ({ ({ s1 with reachable := true, holes := [], blockArgs := #[] } : State) with
                store := st', seqUninit := su } : State) with
            holes := s1.holes, blockArgs := #[], locals := s1.locals, seqUninit := s1.uninit,
            uninit := s1.uninit ++ s1.uninit.filter (· ∉ s1.uninit) }) := by
      rcases Bool.eq_false_or_eq_true e.isBlk with hk | hk
      · rw [hnb, hk]
        exact seqWith_single_none _ ie env s1 _ _ _ hh hargs hpoly hinl hE
          (typedAt_cells he _) rfl rfl
      · rw [hnb, hk]
        exact seqWith_single _ ie _ env s1 _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
          (typedAt_cells he _) rfl rfl
    -- the body run in synthesis position (`elabAt_block`)
    have hsy : ((seqWith (elabAt (configWith fr cd) (m + 1)) [ie]
        (some (T, elabCheckedAt (configWith fr cd) (m + 1)))).run env).run s1 =
        .ok (([e.typedAt ie (c + 1)], #[e.cell (c + 1)], true),
          { ({ ({ s1 with reachable := true, holes := [], blockArgs := #[] } : State) with
                store := st', seqUninit := su } : State) with
            holes := s1.holes, blockArgs := #[], locals := s1.locals, seqUninit := s1.uninit,
            uninit := s1.uninit ++ s1.uninit.filter (· ∉ s1.uninit) }) := by
      rcases Bool.eq_false_or_eq_true e.isBlk with hk | hk
      · exact seqWith_single_checked _ ie T _ env s1 _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl
          (hEc hk) (typedAt_cells he _) rfl rfl
      · exact seqWith_single _ ie _ env s1 _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
          (typedAt_cells he _) rfl rfl
    have hst := block_state s hr hba st1 st' L su
    refine ⟨st', s.uninit, ?_, fun _ => ?_, by simp only [BTree.cells]; omega,
      inv_widen st1 st' c (c + 1) T (by omega) hinv1 hinv (fun k hk => hag k hk), ?_⟩
    · rw [elabAt_block fr cd (m + 1) t ie ⟨[ie], bl⟩ rfl info hints env s _ _ _ L hsy
        (typedAt_cells he _) rfl hv hc, hst]
      rfl
    · rw [elabCheckedAt_block fr cd (m + 1) t ie ⟨[ie], bl⟩ rfl info hints env s _ _ _ L hck
        (typedAt_cells he _) rfl hv hc, hst]
      rfl
    · intro k hk
      rw [hag k (by omega), hag1 k hk]

theorem shaped_wax (t : Silmaril.Wasm.IntType) (e : BTree) (he : e.NoRot = true) :
    BTree.Shaped t e (e.wax t) := by
  induction e with
  | «local» k => exact .local k _ _ _ rfl
  | bin o a b iha ihb =>
    simp only [BTree.NoRot, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at he
    obtain ⟨⟨h1, ha⟩, hb⟩ := he
    cases o <;> simp [isRot] at h1 <;>
      exact .bin _ a b _ _ _ _ _ rfl (iha ha) (ihb hb)
  | blk e ih =>
    simp only [BTree.NoRot] at he
    exact .blk e _ _ _ _ (ih he)

/-- Inversion: an instruction equal to `e.wax t` up to locations is shaped. -/
theorem shaped_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (e : BTree) (he : e.NoRot = true)
    (i : Instr Loc) (h : relocInstr l i = relocInstr l (e.wax t)) : BTree.Shaped t e i := by
  induction e generalizing i with
  | «local» k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i x
    exact .local k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | bin o a b iha ihb =>
    simp only [BTree.NoRot, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at he
    obtain ⟨⟨h1, ha⟩, hb⟩ := he
    obtain ⟨d, info, hints⟩ := i
    cases o <;> simp [isRot] at h1 <;>
      (cases d <;> simp [relocInstr, relocDesc, BTree.wax, binBody, Convert.intBinOp, Convert.mk,
        Instr.noLoc, Instr.ofDesc] at h) <;>
      (rename_i op ia ib
       have hop := congrArg Located.desc h.1.1
       simp only [relocLocated, Convert.L, Located.noLoc] at hop
       exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ha ia h.1.2.1)
         (ihb hb ib h.1.2.2))
  | blk e ih =>
    simp only [BTree.NoRot] at he
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, BTree.wax, Convert.mk, Instr.noLoc,
      Instr.ofDesc] at h
    rename_i lb typ body
    obtain ⟨⟨rfl, hty, hbd⟩, -⟩ := h
    obtain ⟨ps, rs⟩ := typ
    obtain ⟨is, bl⟩ := body
    simp only [relocFuncType, relocBlock, Convert.L, Located.noLoc, FuncType.mk.injEq,
      List.map_eq_nil_iff, List.map_nil, List.map_cons, Located.mk.injEq] at hty hbd
    obtain ⟨rfl, hrs⟩ := hty
    obtain ⟨his, -⟩ := hbd
    obtain ⟨r, rfl, hr⟩ : ∃ r, rs = [r] ∧ relocValType l r = Convert.numType (.int t) := by
      rcases rs with _ | ⟨r, _ | ⟨r2, rs⟩⟩ <;> simp_all
      cases t <;> rfl
    have hr' : r = Convert.numType (.int t) := by
      cases t <;> cases r <;> simp_all [relocValType, Convert.numType]
    subst hr'
    obtain ⟨ie, rfl, hie⟩ : ∃ ie, is = [ie] ∧ relocInstr l ie = relocInstr l (BTree.wax t e) := by
      rcases is with _ | ⟨ie, _ | ⟨i2, is⟩⟩ <;> simp_all [relocInstrs]
    exact .blk e ie bl info hints (ih he ie hie)

/-- Every tree's Wax is shaped, rotations included. -/
theorem shaped_wax_all (t : Silmaril.Wasm.IntType) (e : BTree) : BTree.Shaped t e (e.wax t) := by
  induction e with
  | «local» k => exact .local k _ _ _ rfl
  | bin o a b iha ihb =>
    by_cases hr : o = .rotl ∨ o = .rotr
    · rcases hr with rfl | rfl
      · exact .rot _ a b _ _ _ _ _ _ _ rfl rfl iha ihb
      · exact .rot _ a b _ _ _ _ _ _ _ rfl rfl iha ihb
    · have h1 : o ≠ .rotl := fun e => hr (Or.inl e)
      have h2 : o ≠ .rotr := fun e => hr (Or.inr e)
      cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
        exact .bin _ a b _ _ _ _ _ rfl iha ihb
  | blk e ih => exact .blk e _ _ _ _ ih

/-- Inversion for every tree, rotations included: an instruction equal to `e.wax t` up to
locations is shaped. -/
theorem shaped_of_reloc_all (l : Loc) (t : Silmaril.Wasm.IntType) (e : BTree) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l (e.wax t)) : BTree.Shaped t e i := by
  induction e generalizing i with
  | «local» k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i x
    exact .local k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | bin o a b iha ihb =>
    obtain ⟨d, info, hints⟩ := i
    by_cases hr : o = .rotl ∨ o = .rotr
    · have hbody : (BTree.bin o a b).wax t =
          Convert.method (rotName o) (a.wax t) [b.wax t] := by
        rcases hr with rfl | rfl <;> rfl
      have hop : Convert.intBinOp o = none := by rcases hr with rfl | rfl <;> rfl
      rw [hbody] at h
      cases d <;> simp [relocInstr, relocDesc, Convert.method, Convert.mk, Instr.noLoc,
        Instr.ofDesc] at h
      rename_i callee args
      obtain ⟨⟨hcal, hargs⟩, -⟩ := h
      obtain ⟨cd, finfo, fhints⟩ := callee
      cases cd <;> simp [relocInstr, relocDesc] at hcal
      rename_i recv m
      rcases args with _ | ⟨ib, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hargs
      exact .rot o a b m finfo fhints recv ib info hints hop
        (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hcal.1.2)
        (iha recv hcal.1.1) (ihb ib hargs)
    · have h1 : o ≠ .rotl := fun e => hr (Or.inl e)
      have h2 : o ≠ .rotr := fun e => hr (Or.inr e)
      cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
        (cases d <;> simp [relocInstr, relocDesc, BTree.wax, binBody, Convert.intBinOp, Convert.mk,
          Instr.noLoc, Instr.ofDesc] at h) <;>
        (rename_i op ia ib
         have hop := congrArg Located.desc h.1.1
         simp only [relocLocated, Convert.L, Located.noLoc] at hop
         exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ia h.1.2.1)
           (ihb ib h.1.2.2))
  | blk e ih =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, BTree.wax, Convert.mk, Instr.noLoc,
      Instr.ofDesc] at h
    rename_i lb typ body
    obtain ⟨⟨rfl, hty, hbd⟩, -⟩ := h
    obtain ⟨ps, rs⟩ := typ
    obtain ⟨is, bl⟩ := body
    simp only [relocFuncType, relocBlock, Convert.L, Located.noLoc, FuncType.mk.injEq,
      List.map_eq_nil_iff, List.map_nil, List.map_cons, Located.mk.injEq] at hty hbd
    obtain ⟨rfl, hrs⟩ := hty
    obtain ⟨his, -⟩ := hbd
    obtain ⟨r, rfl, hr⟩ : ∃ r, rs = [r] ∧ relocValType l r = Convert.numType (.int t) := by
      rcases rs with _ | ⟨r, _ | ⟨r2, rs⟩⟩ <;> simp_all
      cases t <;> rfl
    have hr' : r = Convert.numType (.int t) := by
      cases t <;> cases r <;> simp_all [relocValType, Convert.numType]
    subst hr'
    obtain ⟨ie, rfl, hie⟩ : ∃ ie, is = [ie] ∧ relocInstr l ie = relocInstr l (BTree.wax t e) := by
      rcases is with _ | ⟨ie, _ | ⟨i2, is⟩⟩ <;> simp_all [relocInstrs]
    exact .blk e ie bl info hints (ih ie hie)

/-- The value cell of `e` holds `T` in a store that is `T` from `c` on and has `e`'s cells. -/
theorem get_cell (e : BTree) (st : Store) (c : Nat) (T : IValType) (hi : StoreInv st c T)
    (hsz : st.nodes.size = c + e.cells) : st.get (e.cell c) = .valtype T :=
  (find_bounds st c T hi _ (cell_range e c).1 (by have := (cell_range e c).2; omega)).2.2

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab
