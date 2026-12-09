module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms

@[expose] public section

/-! # Proofs: production elaboration of nested `STree` instructions

See `Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms` for the statements. `elab_shaped` is
by induction on `STree.Shaped`, with the claim for every fuel `n ≥ e.elabDepth`:
* **leaf, operator, rotation**: as `BTreeElab`'s induction (`elabAt_get_local`,
  `elabAt_binOp_num`/`elabAt_binOp_int`, `elabAt_rot_cfg`, `merge_inv`);
* **block**: #9445's `elabAt_block` / `elabCheckedAt_block`, with the body's `seqWith` step from
  the hypothesis (`seqWith_st`, `seqWith_st_chk`);
* **`if`**: `ite_step` composes #9517's seam `elabAt_ite` with the hypotheses for the condition
  and the two branches (`seqWith_st`). Synthesis at `n + 1` is `ite_step` one level down; check
  position at `n + 1` is `elabCheckedAt_ite` over `ite_step` two levels down.

The synthesis and check halves are separate `STreeRuns` facts, each with its own result store:
at different fuels the runs are not compared. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The value type of every cell. -/
abbrev T : IValType := ⟨Convert.numType (.int .i32), none⟩

theorem append_filter_self (l : List Cell) : l ++ l.filter (· ∉ l) = l := by
  simp

theorem cell_range (e : STree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.cells := by
  induction e generalizing c with
  | «local» k => simp [STree.cell, STree.cells]
  | bin o a b iha ihb =>
    have := iha c
    simp only [STree.cell, STree.cells]; omega
  | blk e ih => simp [STree.cell, STree.cells]
  | ite c a b ihc iha ihb => simp only [STree.cell, STree.cells]; omega

theorem typedAt_cells {e : STree} {i : Instr Loc} (h : STree.Shaped e i) (c : Nat) :
    (e.typedAt i c).info.cells = #[e.cell c] := by
  cases h <;> rfl

theorem holeEvents_shaped {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) :
    (holeEvents i).filter (·.1) = [] := by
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
  | ite c a b ic ia ib tl el info hints hc ha hb ihc iha ihb =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      ihc]

theorem classify_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    classifyTrailing i.desc = e.isNest := by
  cases h <;> rfl

theorem nested_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    Control.nestedBlock i.desc = e.isNest := by
  cases h <;> rfl

theorem statementArgs_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    statementArgs 0 i.desc = 0 := by
  cases h <;> rfl

theorem stackPolymorphic_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    stackPolymorphic i.desc = false := by
  cases h <;> rfl

theorem inlineStatement_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    inlineStatement i.desc = false := by
  cases h <;> rfl

/-- The value cell of `e` holds `T` in a store that is `T` from `c` on and has `e`'s cells. -/
theorem get_cell (e : STree) (st : Store) (c : Nat) (U : IValType) (hi : StoreInv st c U)
    (hsz : st.nodes.size = c + e.cells) : st.get (e.cell c) = .valtype U :=
  (find_bounds st c U hi _ (cell_range e c).1 (by have := (cell_range e c).2; omega)).2.2

/-- One `seqWith` step on a single statement with **no** trailing type. -/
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

/-- The induction hypothesis at fuel `k + 1`, from any entry state. -/
def Hyp (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (e : STree)
    (i : Instr Loc) (k : Nat) : Prop :=
  ∀ s, LocalsTyped s T → StoreDesc s.store → s.reachable = true → s.blockArgs = #[] →
    STreeRuns (elabAt (configWith fr cd) (k + 1) i) env s (e.typedAt i s.store.nodes.size)
      e.cells ∧
    (e.isNest = true →
      STreeRuns (elabCheckedAt (configWith fr cd) (k + 1) T i) env s
        (e.typedAt i s.store.nodes.size) e.cells)

/-- A branch or block body `[i]` with trailing type `T` (synthesis-position block, `if`
branch): a block or `if` is checked, anything else synthesized. -/
theorem seqWith_st (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (m : Nat) (H : Hyp fr cd env e i m)
    (X : State) (hs : LocalsTyped X T) (hds : StoreDesc X.store) :
    ∃ st', ((seqWith (elabAt (configWith fr cd) (m + 1)) [i]
        (some (T, elabCheckedAt (configWith fr cd) (m + 1)))).run env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size T ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? := by
  have hs' : LocalsTyped { X with reachable := true, holes := [], blockArgs := #[] } T :=
    fun k => hs k
  have hH := H { X with reachable := true, holes := [], blockArgs := #[] } hs' hds rfl rfl
  have hh := holeEvents_shaped hsh
  have hcl := classify_shaped hsh
  have hargs := statementArgs_shaped hsh
  have hpoly := stackPolymorphic_shaped hsh
  have hinl := inlineStatement_shaped hsh
  rcases Bool.eq_false_or_eq_true e.isNest with hk | hk
  · obtain ⟨st', su, hE, hsz, hinv, hag⟩ := hH.2 hk
    refine ⟨st', ?_, hsz, hinv, hag⟩
    rw [seqWith_single_checked _ i _ _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl
      hE (typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]
  · obtain ⟨st', su, hE, hsz, hinv, hag⟩ := hH.1
    refine ⟨st', ?_, hsz, hinv, hag⟩
    rw [seqWith_single _ i _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
      (typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]

/-- A check-position block's body `[i]`: a block or `if` synthesizes (`trailingResult`), anything
else is checked by the trailing type, which synthesizes it. -/
theorem seqWith_st_chk (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (m : Nat) (H : Hyp fr cd env e i m)
    (X : State) (hs : LocalsTyped X T) (hds : StoreDesc X.store) :
    ∃ st', ((seqWith (elabAt (configWith fr cd) (m + 1)) [i]
        (if Control.nestedBlock i.desc then none
          else some (T, elabCheckedAt (configWith fr cd) (m + 1)))).run env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size T ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? := by
  have hs' : LocalsTyped { X with reachable := true, holes := [], blockArgs := #[] } T :=
    fun k => hs k
  obtain ⟨st', su, hE, hsz, hinv, hag⟩ :=
    (H { X with reachable := true, holes := [], blockArgs := #[] } hs' hds rfl rfl).1
  have hh := holeEvents_shaped hsh
  have hcl := classify_shaped hsh
  have hnb := nested_shaped hsh
  have hargs := statementArgs_shaped hsh
  have hpoly := stackPolymorphic_shaped hsh
  have hinl := inlineStatement_shaped hsh
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rcases Bool.eq_false_or_eq_true e.isNest with hk | hk
  · simp only [hnb, hk, ↓reduceIte]
    rw [seqWith_single_none _ i env X _ _ _ hh hargs hpoly hinl hE (typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]
  · simp only [hnb, hk, Bool.false_eq_true, ↓reduceIte]
    rw [seqWith_single _ i _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
      (typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]

/-- The state a block leaves, from a reachable state with no pending block arguments. -/
theorem block_state (s : State) (hr : s.reachable = true) (hb : s.blockArgs = #[])
    (st1 st' : Store) (L : LabelInfo) :
    let X : State := { s with store := st1, labels := L :: s.labels }
    ({ ({ X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit } :
        State) with labels := s.labels, reachable := true } : State) =
      { s with store := st', seqUninit := s.uninit } := by
  cases s
  simp only at hr hb
  subst hr hb
  rfl

/-- The state the `if` leaves, from a reachable entry state with no pending block arguments. -/
theorem ite_state (s : State) (hr : s.reachable = true) (hb : s.blockArgs = #[])
    (st1 stm st2 st3 : Store) (su1 : List Cell) (L : LabelInfo) :
    let s1 : State := { s with store := st1, seqUninit := su1 }
    let sA : State := { s1 with store := stm, labels := L :: s1.labels }
    let s2 : State := { sA with store := st2, reachable := true, blockArgs := #[],
                                seqUninit := sA.uninit }
    let s2r : State := { s2 with reachable := true }
    let s3 : State := { s2r with store := st3, reachable := true, blockArgs := #[],
                                 seqUninit := s2r.uninit }
    ({ s3 with labels := s1.labels, locals := s1.locals, reachable := true } : State) =
      { s with store := st3, seqUninit := s.uninit } := by
  cases s
  simp only at hr hb
  subst hr hb
  rfl

/-- **The `if` step**: `elabAt (k + 2)` on a shaped `if`, given the hypotheses for its three
parts at fuel `k + 1`. -/
theorem ite_step (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {c a b : STree} {ic ia ib : Instr Loc} (hc : STree.Shaped c ic) (ha : STree.Shaped a ia)
    (hb : STree.Shaped b ib) (tl el info : Loc) (hints : Hints) (k : Nat)
    (Hc : Hyp fr cd env c ic k) (Ha : Hyp fr cd env a ia k) (Hb : Hyp fr cd env b ib k)
    (s : State) (hs : LocalsTyped s T) (hds : StoreDesc s.store) (hr : s.reachable = true)
    (hba : s.blockArgs = #[]) :
    STreeRuns (elabAt (configWith fr cd) (k + 2)
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
          info hints)) env s
      ((STree.ite c a b).typedAt
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
          info hints) s.store.nodes.size) (STree.ite c a b).cells := by
  let c0 := s.store.nodes.size
  -- the condition
  obtain ⟨st1, su1, hC, hsz1, hinv1, hag1⟩ := (Hc s hs hds hr hba).1
  let s1 : State := { s with store := st1, seqUninit := su1 }
  have hvc : st1.get (c.cell c0) = .valtype i32 := get_cell c st1 c0 T hinv1 hsz1
  -- the result cell and the label
  let cr := st1.nodes.size
  have hcrq : cr = c0 + c.cells := hsz1
  let stm := (st1.make (.valtype T)).2
  let L : LabelInfo := ⟨none, some #[cr], [], false⟩
  have hszm : stm.nodes.size = cr + 1 := by simp [stm, cr, Store.make]
  have hagm : ∀ k, k < cr → stm.nodes[k]? = st1.nodes[k]? := by
    intro k hk
    have hne : k ≠ st1.nodes.size := by omega
    simp [stm, Store.make, Array.getElem?_push, hne]
  have hinvm : StoreInv stm cr T := inv_make st1 T hinv1.1
  have hinv1m : StoreInv stm c0 T :=
    inv_widen st1 stm c0 cr T (by omega) hinv1 hinvm (fun k hk => hagm k hk)
  let sA : State := { s1 with store := stm, labels := L :: s1.labels }
  have hsA : LocalsTyped sA T :=
    fun k => LocalsTyped.transfer hs hds stm (by omega)
      (fun j hj => (hagm j (by omega)).trans (hag1 j hj)) k
  -- the then-branch
  obtain ⟨st2, hA, hsz2, hinv2, hag2⟩ := seqWith_st fr cd env ha k Ha sA hsA hinvm.1
  have hszA : sA.store.nodes.size = cr + 1 := hszm
  simp only [hszA] at hA hsz2 hinv2 hag2
  have hinvA : StoreInv st2 c0 T :=
    inv_widen stm st2 c0 (cr + 1) T (by omega) hinv1m hinv2 (fun k hk => hag2 k hk)
  let s2 : State := { sA with store := st2, reachable := true, blockArgs := #[],
                              seqUninit := sA.uninit }
  have hs2 : LocalsTyped { s2 with reachable := true } T :=
    fun k => LocalsTyped.transfer hs hds st2 (by omega)
      (fun j hj => ((hag2 j (by omega)).trans (hagm j (by omega))).trans (hag1 j hj)) k
  -- the else-branch
  obtain ⟨st3, hB, hsz3, hinv3, hag3⟩ := seqWith_st fr cd env hb k Hb
    { s2 with reachable := true } hs2 hinvA.1
  have hsz2' : ({ s2 with reachable := true } : State).store.nodes.size = cr + 1 + a.cells := hsz2
  simp only [hsz2'] at hB hsz3 hinv3 hag3
  have hinvB : StoreInv st3 c0 T :=
    inv_widen st2 st3 c0 (cr + 1 + a.cells) T (by omega) hinvA hinv3 (fun k hk => hag3 k hk)
  -- the end checks
  have hagree : ∀ j, j < cr + 1 → st3.nodes[j]? = stm.nodes[j]? :=
    fun j hj => (hag3 j (by omega)).trans (hag2 j hj)
  have hcr : st3.get cr = .valtype T := by
    rw [← get_prefix stm st3 hinvm.1 cr (by omega) (by omega)
      (fun k hk => (hagree k (by omega)).symm)]
    exact get_make_new st1 (.valtype T)
  have hva : st3.get (a.cell (cr + 1)) = .valtype T := by
    have hra := cell_range a (cr + 1)
    rw [← get_prefix st2 st3 hinv2.1 _ (by omega) (by omega)
      (fun k hk => (hag3 k (by omega)).symm)]
    exact get_cell a st2 (cr + 1) T hinv2 hsz2
  have hvb : st3.get (b.cell (cr + 1 + a.cells)) = .valtype T :=
    get_cell b st3 _ T hinv3 hsz3
  have hE := elabAt_ite fr cd (k + 1) .i32 ic ia ib tl el info hints env s s1 _ _ _ _ _
    (c.cell c0) _ _ L hC (typedAt_cells hc c0) hvc hA hB rfl hva hvb hcr
  have hst := ite_state s hr hba st1 stm st2 st3 su1 L
  simp only at hst
  rw [hst] at hE
  refine ⟨st3, s.uninit, ?_, by simp only [STree.cells]; omega, hinvB, fun j hj => ?_⟩
  · have hcrq' : s.store.nodes.size + c.cells = st1.nodes.size := hsz1.symm
    rw [hE]; simp only [STree.typedAt]; rw [hcrq']
  · rw [hag3 j (by omega), hag2 j (by omega), hagm j (by omega), hag1 j hj]

/-- **The `STree` induction.** -/
theorem elab_shaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) :
    ∀ n, e.elabDepth ≤ n → Hyp fr cd env e i n := by
  have hT : T.typ = .i32 ∨ T.typ = .i64 := Or.inl rfl
  induction hsh with
  | «local» k x info hints hx =>
    intro n _ s hs hd _ _
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨⟨(s.store.make (.valtype _)).2, s.seqUninit, ?_, ?_, inv_make _ _ hd, ?_⟩,
      by simp [STree.isNest]⟩
    · rw [elabAt_get_local (configWith fr cd) n x info hints env s l _ hl hlt hu]
      rfl
    · simp [Store.make, STree.cells]
    · intro j hj
      simp only [Store.make]
      rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    intro n hn s hs hd hr hba
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [STree.elabDepth] at hn; omega⟩
    simp only [STree.elabDepth] at hn
    obtain ⟨st1, su1, hA, hs1z, hi1, hag1⟩ := (iha m (by omega) s hs hd hr hba).1
    have hs1 : LocalsTyped { s with store := st1, seqUninit := su1 } _ :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    obtain ⟨st2, su2, hB, hs2z, hi2, hag2⟩ := (ihb m (by omega)
      { s with store := st1, seqUninit := su1 } hs1 hi1.1 hr hba).1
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
    refine ⟨?_, by simp [STree.isNest]⟩
    simp only [STreeRuns, STree.typedAt, STree.cells]
    cases o <;> simp [Convert.intBinOp] at hop
    all_goals first
      | (refine ⟨_, su2, int ?_, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
         · rw [← hop]; trivial
         · rw [hmi.2.1]; omega)
      | exact ⟨st2, su2, num (by simp [← hop]), by omega, hi12, hagree⟩
  | rot o a b mth finfo fhints ia ib info hints hop hm ha hb iha ihb =>
    intro n hn s hs hd hr hba
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [STree.elabDepth] at hn; omega⟩
    simp only [STree.elabDepth] at hn
    obtain ⟨st1, su1, hA, hs1z, hi1, hag1⟩ := (iha m (by omega) s hs hd hr hba).1
    have hs1 : LocalsTyped { s with store := st1, seqUninit := su1 } _ :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    obtain ⟨st2, su2, hB, hs2z, hi2, hag2⟩ := (ihb m (by omega)
      { s with store := st1, seqUninit := su1 } hs1 hi1.1 hr hba).1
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
    refine ⟨⟨_, su2, hR, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩,
      by simp [STree.isNest]⟩
    rw [hmi.2.1]; simp only [STree.cells]; omega
  | blk e ie bl info hints he ihe =>
    intro n hn s hs hd hr hba
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [STree.elabDepth] at hn; omega⟩
    simp only [STree.elabDepth] at hn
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
    have hs1 : LocalsTyped s1 T :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    have hsz1' : s1.store.nodes.size = c + 1 := hsz1
    have hc' : ∀ st', StoreInv st' (c + 1) T → st'.nodes.size = c + 1 + e.cells →
        (∀ k, k < c + 1 → st'.nodes[k]? = st1.nodes[k]?) →
        st'.get (e.cell (c + 1)) = .valtype T ∧ st'.get c = .valtype T := by
      intro st' hinv hsz hag
      refine ⟨get_cell e st' (c + 1) T hinv hsz, ?_⟩
      rw [← get_prefix st1 st' hinv1.1 c (by omega) (by omega)
        (fun k hk => (hag k (by omega)).symm)]
      exact get_make_new s.store (.valtype T)
    have hst := fun st' => block_state s hr hba st1 st' L
    simp only at hst
    have hagT : ∀ st' : Store, (∀ k, k < c + 1 → st'.nodes[k]? = st1.nodes[k]?) →
        ∀ k, k < c → st'.nodes[k]? = s.store.nodes[k]? :=
      fun st' hag k hk => by rw [hag k (by omega), hag1 k hk]
    refine ⟨?_, fun _ => ?_⟩
    · obtain ⟨st', hsy, hsz, hinv, hag⟩ := seqWith_st fr cd env he m (ihe m (by omega)) s1 hs1
        hinv1.1
      simp only [hsz1'] at hsy hsz hinv hag
      have ⟨hv, hc⟩ := hc' st' hinv hsz hag
      refine ⟨st', s.uninit, ?_, by simp only [STree.cells]; omega,
        inv_widen st1 st' c (c + 1) T (by omega) hinv1 hinv (fun k hk => hag k hk), hagT st' hag⟩
      rw [elabAt_block fr cd (m + 1) .i32 ie ⟨[ie], bl⟩ rfl info hints env s _ _ _ L hsy
        (typedAt_cells he _) rfl hv hc, hst]
      rfl
    · obtain ⟨st', hck, hsz, hinv, hag⟩ := seqWith_st_chk fr cd env he m (ihe m (by omega)) s1
        hs1 hinv1.1
      simp only [hsz1'] at hck hsz hinv hag
      have ⟨hv, hc⟩ := hc' st' hinv hsz hag
      refine ⟨st', s.uninit, ?_, by simp only [STree.cells]; omega,
        inv_widen st1 st' c (c + 1) T (by omega) hinv1 hinv (fun k hk => hag k hk), hagT st' hag⟩
      rw [elabCheckedAt_block fr cd (m + 1) .i32 ie ⟨[ie], bl⟩ rfl info hints env s _ _ _ L hck
        (typedAt_cells he _) rfl hv hc, hst]
      rfl
  | ite c a b ic ia ib tl el info hints hc ha hb ihc iha ihb =>
    intro n hn s hs hd hr hba
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only [STree.elabDepth] at hn; omega⟩
    simp only [STree.elabDepth] at hn
    refine ⟨ite_step fr cd env hc ha hb tl el info hints (m + 1) (ihc _ (by omega))
      (iha _ (by omega)) (ihb _ (by omega)) s hs hd hr hba, fun _ => ?_⟩
    obtain ⟨st', su, hE, hsz, hinv, hag⟩ := ite_step fr cd env hc ha hb tl el info hints m
      (ihc _ (by omega)) (iha _ (by omega)) (ihb _ (by omega)) s hs hd hr hba
    refine ⟨st', su, ?_, hsz, hinv, hag⟩
    exact elabCheckedAt_ite fr cd (m + 1) .i32 ic ia ib tl el info hints env s _ _ hE _ rfl
      (get_cell (.ite c a b) st' _ T hinv hsz)

/-! ### Shapes -/

/-- Every tree's Wax is shaped, rotations included. -/
theorem shaped_wax (e : STree) : STree.Shaped e e.wax := by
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
  | ite c a b ihc iha ihb => exact .ite c a b _ _ _ _ _ _ _ ihc iha ihb

/-- Inversion for every tree, rotations included: an instruction equal to `e.wax` up to
locations is shaped. -/
theorem shaped_of_reloc (l : Loc) (e : STree) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l e.wax) : STree.Shaped e i := by
  induction e generalizing i with
  | «local» k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, STree.wax, Convert.mk, Instr.noLoc,
      Instr.ofDesc] at h
    rename_i x
    exact .local k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | bin o a b iha ihb =>
    obtain ⟨d, info, hints⟩ := i
    by_cases hr : o = .rotl ∨ o = .rotr
    · have hbody : (STree.bin o a b).wax = Convert.method (rotName o) a.wax [b.wax] := by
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
        (cases d <;> simp [relocInstr, relocDesc, STree.wax, binBody, Convert.intBinOp,
          Convert.mk, Instr.noLoc, Instr.ofDesc] at h) <;>
        (rename_i op ia ib
         have hop := congrArg Located.desc h.1.1
         simp only [relocLocated, Convert.L, Located.noLoc] at hop
         exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ia h.1.2.1)
           (ihb ib h.1.2.2))
  | blk e ih =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, STree.wax, Convert.mk, Instr.noLoc,
      Instr.ofDesc] at h
    rename_i lb typ body
    obtain ⟨⟨rfl, hty, hbd⟩, -⟩ := h
    obtain ⟨ps, rs⟩ := typ
    obtain ⟨is, bl⟩ := body
    simp only [relocFuncType, relocBlock, Convert.L, Located.noLoc, FuncType.mk.injEq,
      List.map_eq_nil_iff, List.map_nil, List.map_cons, Located.mk.injEq] at hty hbd
    obtain ⟨rfl, hrs⟩ := hty
    obtain ⟨his, -⟩ := hbd
    obtain ⟨r, rfl, hr⟩ : ∃ r, rs = [r] ∧
        relocValType l r = Convert.numType (.int .i32) := by
      rcases rs with _ | ⟨r, _ | ⟨r2, rs⟩⟩ <;> simp_all
      rfl
    have hr' : r = Convert.numType (.int .i32) := by
      cases r <;> simp_all [relocValType, Convert.numType]
    subst hr'
    obtain ⟨ie, rfl, hie⟩ : ∃ ie, is = [ie] ∧ relocInstr l ie = relocInstr l e.wax := by
      rcases is with _ | ⟨ie, _ | ⟨i2, is⟩⟩ <;> simp_all [relocInstrs]
    exact .blk e ie bl info hints (ih ie hie)
  | ite c a b ihc iha ihb =>
    obtain ⟨d, info, hints⟩ := i
    simp only [STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr,
      Instr.mk.injEq] at h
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
    exact .ite c a b ic ia ib tl el info hints (ihc ic hic) (iha ia hth) (ihb ib hel)

/-! ### The embedded fragment -/

theorem wax_toS (e : BTree) : e.toS.wax = e.wax .i32 := by
  induction e with
  | «local» k => rfl
  | bin o a b iha ihb => simp only [BTree.toS, STree.wax, BTree.wax, iha, ihb]
  | blk e ih => simp only [BTree.toS, STree.wax, BTree.wax, ih]

theorem iWax_toS (c a b : BTree) : (STree.ite c.toS a.toS b.toS).wax = iWax c a b := by
  simp only [STree.wax, wax_toS, iWax]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab
