module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: production elaboration of one unlabelled result-valued `if`

See `Silmaril.Wasm.Wax.Full.Decompile.Param.IteElab.Thms` for the statements.
* `elabLane_ite` unfolds the control lane's `.if_` arm directly:
  * `takeArgs` is a no-op;
  * the condition is synthesized, then checked against `i32` (`checkWith_value`);
  * `declaredResults` makes the fresh result cell (`resolveValType_int`), and `singleResult`
    reads it back (`get_make_new`);
  * the label push, the two branch `seqWith` runs (premises), the label pop and locals restore;
  * `checkEnd` on each reachable branch end, which is `checkValues_one`.
* `elabAt_ite` unfolds the dispatcher once: the control lane is first. `elabCheckedAt_ite`: all
  three check modes decline (`checked_decline_ite`, by `rfl`), then `elabAt` and `checkWith`.
* `elab_ite_bTree` composes these with #9452's `elab_bTree`:
  * for the condition, at the entry state;
  * for each branch, through `seqWith_bTreeAt` (`seqWith_single`, or `seqWith_single_checked`
    for a block).

  The store facts come from `inv_make`, `inv_widen`, `get_prefix` and `BTree.get_cell`.
  `ite_state` folds the exit state back to the entry state with the new store. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveValType_int (loc : Loc) (t : Silmaril.Wasm.IntType) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int t))).run env).run s =
      .ok (⟨Convert.numType (.int t), none⟩, s) := by
  cases t <;>
  simp [resolveValType, resolveValType.go, Convert.numType, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run]

theorem checkWith_value (h : Hooks) (loc : Loc) (c : Cell) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (s : State)
    (hc : s.store.get c = .valtype T) :
    ((checkWith h loc c T).run env).run s = .ok ((), s) := by
  rcases T with ⟨tt, ta⟩
  simp only at hT
  rcases hT with rfl | rfl <;>
  simp [checkWith, check, getT, hc, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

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

/-- **The `if` seam.** Production `Control.elabLane` on `if ic { ia } else { ib }` (no label,
no parameters, the one declared integer result `T`, synthesis position), given the condition's
elaboration and the two branch `seqWith` runs. -/
theorem elabLane_ite (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) (t : Silmaril.Wasm.IntType)
    (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 s3 : State) (c' a' b' : TypedInstr) (vc va vb : Cell) (L' : LabelInfo)
    (hc : ((ei ic).run env).run s = .ok (c', s1)) (hcc : c'.info.cells = #[vc])
    (hvc : s1.store.get vc = .valtype i32)
    (hA : ((seqWith ei [ia] (some (⟨Convert.numType (.int t), none⟩, ec))).run env).run
        { s1 with store := (s1.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                  labels := ⟨none, some #[s1.store.nodes.size], [], false⟩ :: s1.labels } =
      .ok (([a'], #[va], true), s2))
    (hB : ((seqWith ei [ib] (some (⟨Convert.numType (.int t), none⟩, ec))).run env).run
        { s2 with reachable := true } = .ok (([b'], #[vb], true), s3))
    (hlab : s3.labels = L' :: s1.labels)
    (hva : s3.store.get va = .valtype ⟨Convert.numType (.int t), none⟩)
    (hvb : s3.store.get vb = .valtype ⟨Convert.numType (.int t), none⟩)
    (hcr : s3.store.get s1.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((Control.elabLane (hooksOf cfg ei ec)
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s =
      .ok (some (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ c' ⟨[a'], tl⟩
            (some ⟨[b'], el⟩)) (annot #[s1.store.nodes.size] info) hints),
        { s3 with labels := s1.labels, locals := s1.locals, reachable := true }) := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 := by
    cases t <;> simp [Convert.numType]
  have hres := resolveValType_int info t env s1
  have hnew := get_make_new s1.store (.valtype ⟨Convert.numType (.int t), none⟩)
  have hw := checkWith_value (hooksOf cfg ei ec) ic.info vc i32 (Or.inl rfl) env s1 hvc
  have hcvA := checkValues_one (hooksOf cfg ei ec) info va s1.store.nodes.size env
    { s3 with labels := s1.labels, locals := s1.locals, reachable := true } _ hT hcr hva
  have hcvB := checkValues_one (hooksOf cfg ei ec) info vb s1.store.nodes.size env
    { s3 with labels := s1.labels, locals := s1.locals, reachable := true } _ hT hcr hvb
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hc hres hw hA hB hcvA hcvB
  have hm1 : (s1.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).1 = s1.store.nodes.size :=
    rfl
  rw [hm1] at hnew
  have hone : ((one c').run env).run s1 = .ok (vc, s1) := by
    simp only [one, hcc]; rfl
  simp only [ReaderT.run, StateT.run] at hone
  let I : Instr Loc :=
    .mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info hints
  have hd : I.desc = .if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩) :=
    rfl
  have hi : I.info = info := rfl
  have hh : I.hints = hints := rfl
  show ((Control.elabLane (hooksOf cfg ei ec) I).run env).run s = _
  unfold Control.elabLane
  simp only [hd, hi, hh, takeArgs, Control.declaredResults, Control.singleResult, hooksOf,
    List.mapM_cons, List.mapM_nil, List.isEmpty_nil,
    List.isEmpty_cons, ↓reduceIte, Option.map]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hc, hone, hres, hw, fresh, getT, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, Option.getD_none, Option.getD_some]
  simp only [hm1, hnew, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    ReaderT.bind, ReaderT.pure, StateT.bind, StateT.get, StateT.pure, Except.bind, Except.pure]
  simp only [bind, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.get, StateT.pure,
    Except.bind, pure, Except.pure, hA, StateT.modifyGet, checkEnd, List.tail_cons, ↓reduceIte]
  simp only [hB, hlab, bind, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.get, StateT.pure,
    Except.bind, pure, Except.pure, StateT.modifyGet, List.tail_cons, ↓reduceIte, Bool.true_or]
  simp only [hcvA, hcvB, bind, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.get, StateT.pure,
    Except.bind, pure, Except.pure]

/-- **Synthesis position**, production dispatcher at `n + 1`: the control lane's `.if_` arm. -/
theorem elabAt_ite (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s1 s2 s3 : State) (c' a' b' : TypedInstr) (vc va vb : Cell)
    (L' : LabelInfo)
    (hc : ((elabAt (configWith fr cd) n ic).run env).run s = .ok (c', s1))
    (hcc : c'.info.cells = #[vc]) (hvc : s1.store.get vc = .valtype i32)
    (hA : ((seqWith (elabAt (configWith fr cd) n) [ia]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run env).run
        { s1 with store := (s1.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                  labels := ⟨none, some #[s1.store.nodes.size], [], false⟩ :: s1.labels } =
      .ok (([a'], #[va], true), s2))
    (hB : ((seqWith (elabAt (configWith fr cd) n) [ib]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run env).run
        { s2 with reachable := true } = .ok (([b'], #[vb], true), s3))
    (hlab : s3.labels = L' :: s1.labels)
    (hva : s3.store.get va = .valtype ⟨Convert.numType (.int t), none⟩)
    (hvb : s3.store.get vb = .valtype ⟨Convert.numType (.int t), none⟩)
    (hcr : s3.store.get s1.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabAt (configWith fr cd) (n + 1)
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s =
      .ok (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ c' ⟨[a'], tl⟩ (some ⟨[b'], el⟩))
          (annot #[s1.store.nodes.size] info) hints,
        { s3 with labels := s1.labels, locals := s1.locals, reachable := true }) := by
  have hl := elabLane_ite (configWith fr cd) (elabAt (configWith fr cd) n)
    (elabCheckedAt (configWith fr cd) n) t ic ia ib tl el info hints env s s1 s2 s3 c' a' b' vc va
    vb L' hc hcc hvc hA hB hlab hva hvb hcr
  simp only [ReaderT.run, StateT.run] at hl
  have hcfg : (configWith fr cd).lanes = Control.lane :: (configWith fr cd).lanes.tail := rfl
  rw [show elabAt (configWith fr cd) (n + 1)
      (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
        hints) =
    elabDescWith (configWith fr cd) (elabAt (configWith fr cd) n)
      (elabCheckedAt (configWith fr cd) n)
      (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
        hints) from rfl]
  unfold elabDescWith
  rw [hcfg]
  simp only [Instr.desc, List.forIn_cons, Control.lane, ReaderT.run, StateT.run, bind,
    ReaderT.bind, StateT.bind, Except.bind, hl, pure, ReaderT.pure, StateT.pure, Except.pure]

/-- No check mode of the production configuration handles a declared-result `if`. -/
theorem checked_decline_ite (fr : List (String × String × Bool)) (cd : Bool) (h : Hooks)
    (e : IValType) (t : Silmaril.Wasm.IntType) (ic ia ib : Instr Loc) (tl el info : Loc)
    (hints : Hints) (env : ModuleEnv) (s : State) :
    ∀ ck ∈ (configWith fr cd).checked,
      ((ck h e (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩
        (some ⟨[ib], el⟩)) info hints)).run env).run s = .ok (none, s) := by
  intro ck hck
  simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hck
  rcases hck with rfl | rfl | rfl <;> rfl

/-- **Check position**, production check dispatcher at `n + 2`: every check mode declines, so the
`if` is elaborated by `elabAt` at `n + 1`, then its result cell is checked against `T`. -/
theorem elabCheckedAt_ite (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s' : State) (r : TypedInstr)
    (hr : ((elabAt (configWith fr cd) (n + 1)
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s = .ok (r, s'))
    (cr : Cell) (hcells : r.info.cells = #[cr])
    (hcr : s'.store.get cr = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s = .ok (r, s') := by
  have hcfg : (configWith fr cd).checked =
      [Control.checked, GC.checkedMode cd, Handlers.checked] := rfl
  generalize hh : hooksOf (configWith fr cd) (elabAt (configWith fr cd) (n + 1))
    (elabCheckedAt (configWith fr cd) (n + 1)) = h
  have hd := checked_decline_ite fr cd h ⟨Convert.numType (.int t), none⟩ t ic ia ib tl el info
    hints env s
  have h1 := hd Control.checked (by simp [hcfg])
  have h2 := hd (GC.checkedMode cd) (by simp [hcfg])
  have h3 := hd Handlers.checked (by simp [hcfg])
  have hw := checkWith_value h info cr _ (by cases t <;> simp [Convert.numType]) env s' hcr
  simp only [ReaderT.run, StateT.run] at h1 h2 h3 hr hw
  have hone : ((one r).run env).run s' = .ok (cr, s') := by
    simp only [one, hcells]; rfl
  simp only [ReaderT.run, StateT.run] at hone
  rw [show elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩
      (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
        hints) =
    elabCheckedDescWith (configWith fr cd) (elabAt (configWith fr cd) (n + 1))
      (elabCheckedAt (configWith fr cd) (n + 1)) ⟨Convert.numType (.int t), none⟩
      (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
        hints) from rfl]
  unfold elabCheckedDescWith
  rw [hcfg, hh]
  simp only [List.forIn_cons, List.forIn_nil, bind, ReaderT.bind, StateT.bind, Except.bind,
    ReaderT.run, StateT.run, h1, h2, h3, hr, hone, Instr.info, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  rw [hw]

theorem append_filter_self (l : List Cell) : l ++ l.filter (· ∉ l) = l := by
  have : l.filter (fun x => decide (x ∉ l)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hx]
  simp [this]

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

/-- A branch body `[i]` for a shaped tree, at dispatcher fuel `m + 1` with trailing type `T`: a
block is checked, anything else synthesized (`elab_bTree`). -/
theorem seqWith_bTreeAt (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i) (m : Nat)
    (hd : e.depth ≤ m) (X : State)
    (hs : LocalsTyped X ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc X.store) :
    ∃ st', ((seqWith (elabAt (configWith fr cd) (m + 1)) [i]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) (m + 1)))).run
          env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? := by
  have hs' : LocalsTyped { X with reachable := true, holes := [], blockArgs := #[] }
      ⟨Convert.numType (.int t), none⟩ := fun k => hs k
  obtain ⟨st', su, hE, hEc, hsz, hinv, hag⟩ := elab_bTree fr cd env t hsh m hd
    { X with reachable := true, holes := [], blockArgs := #[] } hs' hds rfl rfl
  have hh := holeEvents_shaped hsh
  have hcl := classify_shaped hsh
  have hargs : statementArgs 0 i.desc = 0 := by cases hsh <;> rfl
  have hpoly : stackPolymorphic i.desc = false := by cases hsh <;> rfl
  have hinl : inlineStatement i.desc = false := by cases hsh <;> rfl
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rcases Bool.eq_false_or_eq_true e.isBlk with hk | hk
  · rw [seqWith_single_checked _ i _ _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl
      (hEc hk) (BTree.typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]
  · rw [seqWith_single _ i _ env X _ _ _ hh hargs (by rw [hcl, hk]) hpoly hinl hE
      (BTree.typedAt_cells hsh _) rfl rfl]
    simp only [append_filter_self]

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

/-- **The instance**: `if c { a } else { b }` over shaped rotation-free `.i32` trees. -/
theorem elab_ite_bTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {c a b : BTree} {ic ia ib : Instr Loc} (hc : BTree.Shaped .i32 c ic)
    (ha : BTree.Shaped .i32 a ia) (hb : BTree.Shaped .i32 b ib) (tl el info : Loc)
    (hints : Hints) (n : Nat) (hd : max c.depth (max a.depth b.depth) + 1 ≤ n) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hba : s.blockArgs = #[]) :
    ∃ st',
      ((elabAt (configWith fr cd) (n + 1)
          (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
            info hints)).run env).run s =
        .ok (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
              (c.typedAt ic s.store.nodes.size)
              ⟨[a.typedAt ia (s.store.nodes.size + c.cells + 1)], tl⟩
              (some ⟨[b.typedAt ib (s.store.nodes.size + c.cells + 1 + a.cells)], el⟩))
            (annot #[s.store.nodes.size + c.cells] info) hints,
          { s with store := st', seqUninit := s.uninit }) ∧
      ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int .i32), none⟩
          (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
            info hints)).run env).run s =
        .ok (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
              (c.typedAt ic s.store.nodes.size)
              ⟨[a.typedAt ia (s.store.nodes.size + c.cells + 1)], tl⟩
              (some ⟨[b.typedAt ib (s.store.nodes.size + c.cells + 1 + a.cells)], el⟩))
            (annot #[s.store.nodes.size + c.cells] info) hints,
          { s with store := st', seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let T : IValType := ⟨Convert.numType (.int .i32), none⟩
  let c0 := s.store.nodes.size
  -- the condition
  obtain ⟨st1, su1, hC, -, hsz1, hinv1, hag1⟩ :=
    elab_bTree fr cd env .i32 hc m (by omega) s hs hds hr hba
  let s1 : State := { s with store := st1, seqUninit := su1 }
  have hvc : st1.get (c.cell c0) = .valtype i32 := BTree.get_cell c st1 c0 T hinv1 hsz1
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
  obtain ⟨st2, hA, hsz2, hinv2, hag2⟩ := seqWith_bTreeAt fr cd env .i32 ha m (by omega) sA hsA
    hinvm.1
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
  obtain ⟨st3, hB, hsz3, hinv3, hag3⟩ := seqWith_bTreeAt fr cd env .i32 hb m (by omega)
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
    have hra := BTree.cell_range a (cr + 1)
    rw [← get_prefix st2 st3 hinv2.1 _ (by omega) (by omega)
      (fun k hk => (hag3 k (by omega)).symm)]
    exact BTree.get_cell a st2 (cr + 1) T hinv2 hsz2
  have hvb : st3.get (b.cell (cr + 1 + a.cells)) = .valtype T :=
    BTree.get_cell b st3 _ T hinv3 hsz3
  have hE := elabAt_ite fr cd (m + 1) .i32 ic ia ib tl el info hints env s s1 _ _ _ _ _
    (c.cell c0) _ _ L hC (BTree.typedAt_cells hc c0) hvc hA hB rfl hva hvb hcr
  have hst := ite_state s hr hba st1 stm st2 st3 su1 L
  simp only at hst
  rw [hst] at hE
  have hres : (BTree.typedAt c ic c0).info.cells = #[c.cell c0] := BTree.typedAt_cells hc c0
  refine ⟨st3, ?_, ?_, by omega, hinvB, fun j hj => ?_⟩
  · rw [hE, ← hcrq]
  · rw [elabCheckedAt_ite fr cd (m + 1) .i32 ic ia ib tl el info hints env s _ _ hE cr rfl hcr,
      ← hcrq]
  · rw [hag3 j (by omega), hag2 j (by omega), hagm j (by omega), hag1 j hj]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteElab
