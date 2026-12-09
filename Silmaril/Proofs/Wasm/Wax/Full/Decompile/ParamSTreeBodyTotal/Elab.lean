module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.Control
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.Measure
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesDescent.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev T : IValType := ⟨Convert.numType (.int .i32), none⟩

private def Runs (ei : Synth) (ec : Check) (env : ModuleEnv) (e : STree) (i : Instr Loc) : Prop :=
  ElabRun env e i (ei i) ∧ ElabCheckRun env e i T (ec T i)

private theorem seqWith_single_none (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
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

/-- A branch or block body with a trailing type checks a block or `if`. -/
private theorem seqWith_st (ei : Synth) (ec : Check) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (H : Runs ei ec env e i)
    (X : State) (hs : LocalsTyped X T) (hds : StoreDesc X.store) :
    ∃ st', ((seqWith ei [i]
        (some (T, ec))).run env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size T ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? := by
  have hs' : LocalsTyped { X with reachable := true, holes := [], blockArgs := #[] } T :=
    fun k => hs k
  let Xr : State := { X with reachable := true, holes := [], blockArgs := #[] }
  have hh := STree.holeEvents_shaped hsh
  have hcl := STree.classifyTrailing_shaped hsh
  have hargs := STree.statementArgs_shaped hsh
  have hpoly := STree.stackPolymorphic_shaped hsh
  have hinl := STree.inlineStatement_shaped hsh
  rcases Bool.eq_false_or_eq_true e.isNest with hk | hk
  · obtain ⟨st', su, hE, hsz, hinv, hag⟩ := H.2 hk rfl Xr hs' hds rfl rfl
    refine ⟨st', ?_, hsz, hinv, hag⟩
    rw [seqWith_single_checked _ i _ _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl
      hE (STree.typedAt_cells hsh _) rfl rfl]
    simp [Xr]
  · obtain ⟨st', su, hE, hsz, hinv, hag⟩ := H.1 Xr hs' hds rfl rfl
    refine ⟨st', ?_, hsz, hinv, hag⟩
    rw [seqWith_single _ i _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
      (STree.typedAt_cells hsh _) rfl rfl]
    simp [Xr]

/-- A check-position block's body `[i]`: a block or `if` synthesizes (`trailingResult`), anything
else is checked by the trailing type, which synthesizes it. -/
private theorem seqWith_st_chk (ei : Synth) (ec : Check) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (H : Runs ei ec env e i)
    (X : State) (hs : LocalsTyped X T) (hds : StoreDesc X.store) :
    ∃ st', ((seqWith ei [i]
        (if Control.nestedBlock i.desc then none
          else some (T, ec))).run env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size T ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? := by
  have hs' : LocalsTyped { X with reachable := true, holes := [], blockArgs := #[] } T :=
    fun k => hs k
  obtain ⟨st', su, hE, hsz, hinv, hag⟩ :=
    H.1 { X with reachable := true, holes := [], blockArgs := #[] } hs' hds rfl rfl
  have hh := STree.holeEvents_shaped hsh
  have hcl := STree.classifyTrailing_shaped hsh
  have hnb := STree.nestedBlock_shaped hsh
  have hargs := STree.statementArgs_shaped hsh
  have hpoly := STree.stackPolymorphic_shaped hsh
  have hinl := STree.inlineStatement_shaped hsh
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rcases Bool.eq_false_or_eq_true e.isNest with hk | hk
  · simp only [hnb, hk, ↓reduceIte]
    rw [seqWith_single_none _ i env X _ _ _ hh hargs hpoly hinl hE (STree.typedAt_cells hsh _) rfl rfl]
    simp
  · simp only [hnb, hk, Bool.false_eq_true, ↓reduceIte]
    rw [seqWith_single _ i _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
      (STree.typedAt_cells hsh _) rfl rfl]
    simp

/-- The state a block leaves, from a reachable state with no pending block arguments. -/
private theorem block_state (s : State) (hr : s.reachable = true) (hb : s.blockArgs = #[])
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
private theorem ite_state (s : State) (hr : s.reachable = true) (hb : s.blockArgs = #[])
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

/-- Run the `if` descriptor with contracts for its three recursive children. -/
private theorem ite_step (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {c a b : STree} {ic ia ib : Instr Loc} (hc : STree.Shaped c ic) (ha : STree.Shaped a ia)
    (hb : STree.Shaped b ib) (tl el info : Loc) (hints : Hints) (ei : Synth) (ec : Check)
    (Hc : Runs ei ec env c ic) (Ha : Runs ei ec env a ia) (Hb : Runs ei ec env b ib)
    (s : State) (hs : LocalsTyped s T) (hds : StoreDesc s.store) (hr : s.reachable = true)
    (hba : s.blockArgs = #[]) :
    STreeRuns (elabDescWith (configWith fr cd) ei ec
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
          info hints)) env s
      ((STree.ite c a b).typedAt
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
          info hints) s.store.nodes.size) (STree.ite c a b).cells := by
  let c0 := s.store.nodes.size
  -- the condition
  obtain ⟨st1, su1, hC, hsz1, hinv1, hag1⟩ := Hc.1 s hs hds hr hba
  let s1 : State := { s with store := st1, seqUninit := su1 }
  have hvc : st1.get (c.cell c0) = .valtype i32 := STree.get_cell c st1 c0 T hinv1 hsz1
  -- the result cell and the label
  let cr := st1.nodes.size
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
  obtain ⟨st2, hA, hsz2, hinv2, hag2⟩ := seqWith_st ei ec env ha Ha sA hsA hinvm.1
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
  obtain ⟨st3, hB, hsz3, hinv3, hag3⟩ := seqWith_st ei ec env hb Hb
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
    have hra := STree.cell_range a (cr + 1)
    rw [← get_prefix st2 st3 hinv2.1 _ (by omega) (by omega)
      (fun k hk => (hag3 k (by omega)).symm)]
    exact STree.get_cell a st2 (cr + 1) T hinv2 hsz2
  have hvb : st3.get (b.cell (cr + 1 + a.cells)) = .valtype T :=
    STree.get_cell b st3 _ T hinv3 hsz3
  have hl := elabLane_ite (configWith fr cd) ei ec .i32 ic ia ib tl el info hints env s s1 _ _ _ _ _
    (c.cell c0) _ _ L hC (STree.typedAt_cells hc c0) hvc hA hB rfl hva hvb hcr
  have hE := desc_of_control fr cd ei ec _ env s _ _ rfl hl
  have hst := ite_state s hr hba st1 stm st2 st3 su1 L
  simp only at hst
  rw [hst] at hE
  refine ⟨st3, s.uninit, ?_, by simp only [STree.cells]; omega, hinvB, fun j hj => ?_⟩
  · have hcrq' : s.store.nodes.size + c.cells = st1.nodes.size := hsz1.symm
    rw [hE]; simp only [STree.typedAt]; rw [hcrq']
  · rw [hag3 j (by omega), hag2 j (by omega), hagm j (by omega), hag1 j hj]

private theorem block_step (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {e : STree} {ie : Instr Loc} (he : e.Shaped ie) (bl info : Loc) (hints : Hints)
    (ei : Synth) (ec : Check) (H : Runs ei ec env e ie)
    (s : State) (hs : LocalsTyped s T) (hd : StoreDesc s.store) (hr : s.reachable = true)
    (hba : s.blockArgs = #[]) :
    let i : Instr Loc := .mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ ⟨[ie], bl⟩) info hints
    let r := (STree.blk e).typedAt i s.store.nodes.size
    STreeRuns (elabDescWith (configWith fr cd) ei ec i) env s r (STree.blk e).cells ∧
      STreeRuns (elabCheckedDescWith (configWith fr cd) ei ec T i) env s r (STree.blk e).cells := by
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
    refine ⟨STree.get_cell e st' (c + 1) T hinv hsz, ?_⟩
    rw [← get_prefix st1 st' hinv1.1 c (by omega) (by omega)
      (fun k hk => (hag k (by omega)).symm)]
    exact get_make_new s.store (.valtype T)
  have hst := fun st' => block_state s hr hba st1 st' L
  simp only at hst
  have hagT : ∀ st' : Store, (∀ k, k < c + 1 → st'.nodes[k]? = st1.nodes[k]?) →
      ∀ k, k < c → st'.nodes[k]? = s.store.nodes[k]? :=
    fun st' hag k hk => by rw [hag k (by omega), hag1 k hk]
  refine ⟨?_, ?_⟩
  · obtain ⟨st', hsy, hsz, hinv, hag⟩ := seqWith_st ei ec env he H s1 hs1
      hinv1.1
    simp only [hsz1'] at hsy hsz hinv hag
    have ⟨hv, hc⟩ := hc' st' hinv hsz hag
    refine ⟨st', s.uninit, ?_, by simp only [STree.cells]; omega,
      inv_widen st1 st' c (c + 1) T (by omega) hinv1 hinv (fun k hk => hag k hk), hagT st' hag⟩
    rw [desc_block fr cd ei ec .i32 ie ⟨[ie], bl⟩ rfl info hints env s _ _ _ L hsy
      (STree.typedAt_cells he _) rfl hv hc, hst]
    rfl
  · obtain ⟨st', hck, hsz, hinv, hag⟩ := seqWith_st_chk ei ec env he H s1
      hs1 hinv1.1
    simp only [hsz1'] at hck hsz hinv hag
    have ⟨hv, hc⟩ := hc' st' hinv hsz hag
    refine ⟨st', s.uninit, ?_, by simp only [STree.cells]; omega,
      inv_widen st1 st' c (c + 1) T (by omega) hinv1 hinv (fun k hk => hag k hk), hagT st' hag⟩
    rw [checkedDesc_block fr cd ei ec .i32 ie ⟨[ie], bl⟩ rfl info hints env s _ _ _ L hck
      (STree.typedAt_cells he _) rfl hv hc, hst]
    rfl

private theorem synth_step (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (ei : Synth) (ec : Check)
    (he : ∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j < nestDepth i →
      ElabRun env f j (ei j))
    (hc : ∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j < nestDepth i →
      ∀ t, ElabCheckRun env f j t (ec t j)) :
    ElabRun env e i (elabDescWith (configWith fr false) ei ec i) := by
  have hT : T.typ = .i32 ∨ T.typ = .i64 := Or.inl rfl
  cases hsh with
  | «local» k x info hints hx =>
    intro s hs hd _ _
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype _)).2, s.seqUninit, ?_, ?_, inv_make _ _ hd, ?_⟩
    · rw [descStep_get (configWith fr false) ei ec x info hints env s l _ hl hlt hu]
      rfl
    · simp [Store.make, STree.cells]
    · intro j hj
      simp only [Store.make]
      rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]
  | bin o a b op ia ib info hints hop ha hb =>
    intro s hs hd hr hba
    obtain ⟨hla, hlb⟩ := nestDepth_bin_lt op ia ib info hints
    obtain ⟨st1, su1, hA, hs1z, hi1, hag1⟩ := he ha hla s hs hd hr hba
    have hs1 : LocalsTyped { s with store := st1, seqUninit := su1 } _ :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    obtain ⟨st2, su2, hB, hs2z, hi2, hag2⟩ :=
      he hb hlb { s with store := st1, seqUninit := su1 } hs1 hi1.1 hr hba
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ _ (by omega) hi1 hi2 hag2
    have hra := STree.cell_range a s.store.nodes.size
    have hrb := STree.cell_range b (s.store.nodes.size + a.cells)
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ _ hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ _ hi2 (b.cell (s.store.nodes.size + a.cells))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hca := STree.typedAt_cells ha s.store.nodes.size
    have hcb := STree.typedAt_cells hb (s.store.nodes.size + a.cells)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.cells)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size _ hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.cells)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    obtain ⟨st', heq, hs'⟩ := descStep_binOp (configWith fr false) ei ec op ia ib info hints
      env s _ _ _ _ _ _ T o hop hT hA hca hB hcb (.inl hta) (.inl htb)
    simp only [STreeRuns, STree.typedAt, STree.cells]
    rcases hs' with ⟨hst, _, _⟩ | ⟨v, rfl, _, hv⟩
    · rw [hst] at heq
      exact ⟨st2, su2, heq, by omega, hi12, hagree⟩
    · rw [hv (.inl hta)] at heq
      exact ⟨_, su2, heq, by rw [hmi.2.1]; omega, hmi.1,
        fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
  | rot o a b mth finfo fhints ia ib info hints hop hm ha hb =>
    intro s hs hd hr hba
    obtain ⟨hla, hlb⟩ := nestDepth_rot_lt mth ia ib finfo info fhints hints
    obtain ⟨st1, su1, hA, hs1z, hi1, hag1⟩ := he ha hla s hs hd hr hba
    have hs1 : LocalsTyped { s with store := st1, seqUninit := su1 } _ :=
      fun k => LocalsTyped.transfer hs hd st1 (by omega) hag1 k
    obtain ⟨st2, su2, hB, hs2z, hi2, hag2⟩ :=
      he hb hlb { s with store := st1, seqUninit := su1 } hs1 hi1.1 hr hba
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ _ (by omega) hi1 hi2 hag2
    have hra := STree.cell_range a s.store.nodes.size
    have hrb := STree.cell_range b (s.store.nodes.size + a.cells)
    have hta1 := (find_bounds st1 _ _ hi1 (a.cell s.store.nodes.size) hra.1 (by omega)).2.2
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ _ hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ _ hi2 (b.cell (s.store.nodes.size + a.cells))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hca := STree.typedAt_cells ha s.store.nodes.size
    have hcb := STree.typedAt_cells hb (s.store.nodes.size + a.cells)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.cells)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size _ hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.cells)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have hm' : mth.desc = "rotl" ∨ mth.desc = "rotr" := by
      rw [hm]; unfold rotName; split <;> simp
    obtain ⟨v, heq, _, hv⟩ := descStep_rot_flex fr ei ec ia ib mth finfo fhints info hints env
      s _ _ _ _ _ _ T hm' hT hA hca (.inl hta1) hB hcb (.inl hta) (.inl htb)
    rw [hv (.inl hta)] at heq
    refine ⟨_, su2, heq, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
    rw [hmi.2.1]; simp only [STree.cells]; omega
  | blk e ie bl info hints he' =>
    intro s hs hd hr hba
    have hlt := nestDepth_blk_lt ie bl info hints
    exact (block_step fr false env he' bl info hints ei ec
      ⟨he he' hlt, hc he' hlt T⟩ s hs hd hr hba).1
  | ite c a b ic ia ib tl el info hints hc' ha hb =>
    intro s hs hd hr hba
    obtain ⟨hlc, hla, hlb⟩ := nestDepth_ite_lt ic ia ib tl el info hints
    exact ite_step fr false env hc' ha hb tl el info hints ei ec
      ⟨he hc' hlc, hc hc' hlc T⟩ ⟨he ha hla, hc ha hla T⟩ ⟨he hb hlb, hc hb hlb T⟩ s hs hd hr hba

private theorem check_step (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (ei : Synth) (ec : Check)
    (he : ∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j ≤ nestDepth i →
      ElabRun env f j (ei j))
    (hc : ∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j < nestDepth i →
      ∀ t, ElabCheckRun env f j t (ec t j)) (t : IValType) :
    ElabCheckRun env e i t (elabCheckedDescWith (configWith fr false) ei ec t i) := by
  intro hNest ht
  subst t
  cases hsh with
  | «local» | bin | rot => simp [STree.isNest] at hNest
  | blk e ie bl info hints he' =>
    intro s hs hd hr hba
    have hlt := nestDepth_blk_lt ie bl info hints
    exact (block_step fr false env he' bl info hints ei ec
      ⟨he he' (Nat.le_of_lt hlt), hc he' hlt T⟩ s hs hd hr hba).2
  | ite c a b ic ia ib tl el info hints hcond ha hb =>
    intro s hs hd hr hba
    obtain ⟨st', su, hE, hsz, hinv, hag⟩ :=
      he (.ite c a b ic ia ib tl el info hints hcond ha hb) (Nat.le_refl _) s hs hd hr hba
    refine ⟨st', su, ?_, hsz, hinv, hag⟩
    exact checkedDesc_ite fr false ei ec .i32 ic ia ib tl el info hints env s _ _ _ hE rfl
      (STree.get_cell (.ite c a b) st' _ T hinv hsz)

theorem elabAt_sTree (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (n : Nat) (s : State)
    (hs : LocalsTyped s T) (hd : StoreDesc s.store) (hr : s.reachable = true)
    (hba : s.blockArgs = #[]) :
    STreeRuns (elabAt (configWith fr false) n i) env s (e.typedAt i s.store.nodes.size) e.cells ∧
      (e.isNest = true → STreeRuns (elabCheckedAt (configWith fr false) n T i) env s
        (e.typedAt i s.store.nodes.size) e.cells) := by
  obtain ⟨he, hc⟩ := elabAt_of_steps (synth_step fr env) (check_step fr env) hsh n
  exact ⟨he s hs hd hr hba, fun hn => hc T hn rfl s hs hd hr hba⟩

/-- A singleton body in the actual production `elabWith` and `elabCheckedWith` dispatcher. -/
theorem seqWith_sTree_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (X : State) (hs : LocalsTyped X T)
    (hds : StoreDesc X.store) :
    ∃ st', ((seqWith (elabWith (configWith fr false)) [i]
        (some (T, elabCheckedWith (configWith fr false)))).run env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size T ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? := by
  obtain ⟨he, hc⟩ := elabAt_of_steps (synth_step fr env) (check_step fr env) hsh dispatchFuel
  exact seqWith_st _ _ env hsh ⟨he, hc T⟩ X hs hds

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal
