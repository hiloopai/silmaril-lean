module

public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: production `Control.elabBlock` on a value-typed `do T { j; }`

See `Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms` for the statements.
* `elabBlock_value` unfolds `elabBlock` directly:
  * `takeArgs` is a no-op without parameters;
  * `declaredResults` makes the fresh result cell (`resolveValType_int`);
  * `trailingResult` reads that cell back (`get_make_new`);
  * the body's `seqWith` run is the premise;
  * `settleTrailingNested` changes nothing on a value-typed cell (`settle_value`, via
    `resolveOmitted_valtype` and `set_get_self`);
  * the label pop, then `checkEnd` at a reachable end, which is `checkValues_one`.
* `elabAt_block` and `elabCheckedAt_block` unfold the dispatcher once (`rfl`). The control lane and
  `Control.checked` come first in `configWith`, so the lane loop stops at its first entry.
* `seqWith_single_checked` is `seqWith_single` (`OpTreeElabEntry`) with the trailing check branch.
* The representatives compose these with `elabAt_shaped`. The store facts (`inv_make`,
  `find_bounds`, `get_prefix`, `inv_widen`) come from the `OpTreeElabInt` header. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveValType_int (loc : Loc) (t : Silmaril.Wasm.IntType) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int t))).run env).run s =
      .ok (⟨Convert.numType (.int t), none⟩, s) := by
  cases t <;>
  simp [resolveValType, resolveValType.go, Convert.numType, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run]

theorem set_get_self (st : Store) (c : Cell) (v : IValType) (h : st.get c = .valtype v) :
    st.set c (.valtype v) = st := by
  unfold Store.get at h
  unfold Store.set
  split at h
  · rename_i x hx
    have hlt : st.find c < st.nodes.size := by
      rcases Nat.lt_or_ge (st.find c) st.nodes.size with h1 | h1
      · exact h1
      · simp [Array.getElem?_eq_none h1] at hx
    simp only [hlt, ↓reduceIte, Array.set!_eq_setIfInBounds]
    cases st with
    | mk nodes =>
      simp only at hx hlt ⊢
      congr 1
      rw [Array.getElem?_eq_getElem hlt] at hx
      simp only [Option.some.injEq] at hx
      subst h
      rw [← hx]
      simp [Array.setIfInBounds, hlt]
  · cases h

theorem resolveOmitted_valtype (loc : Loc) (c : Cell) (env : ModuleEnv) (s : State) (v : IValType)
    (h : s.store.get c = .valtype v) :
    ((resolveOmitted loc c).run env).run s = .ok (v, s) := by
  have hs := set_get_self s.store c v h
  simp [resolveOmitted, getT, setT, h, hs, bind, ReaderT.bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run]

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

/-- One `seqWith` iteration on a single statement in **check position**: the trailing type is
`some (T, ck)`, the statement qualifies (`classifyTrailing`), and the stack is empty and reachable
before it, so `seqWith` runs `ck T j`. -/
theorem seqWith_single_checked (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
    (T : IValType) (ck : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (s s' : State) (j' : TypedInstr) (c : Cell)
    (hh : (holeEvents j).filter (·.1) = []) (hargs : statementArgs 0 j.desc = 0)
    (htr : classifyTrailing j.desc = true) (hpoly : stackPolymorphic j.desc = false)
    (hinl : inlineStatement j.desc = false)
    (hj : ((ck T j).run env).run { s with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', s'))
    (hcells : j'.info.cells = #[c]) (hholes : s'.holes = []) (hba : s'.blockArgs = #[]) :
    ((seqWith recur [j] (some (T, ck))).run env).run s =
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
    hargs, htr, Bool.and_true, Bool.false_eq_true, List.zip_nil_right]
  simp only [ReaderT.run, StateT.run] at hj
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
    StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    ReaderT.run, StateT.run, Bool.not_false, hinl, Bool.false_eq_true, ↓reduceIte]
  simp only [List.length_singleton, Nat.zero_add, beq_self_eq_true, Array.isEmpty_empty,
    Bool.true_and, Bool.and_self, ↓reduceIte]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run]
  simp only [hj, hholes, List.isEmpty_nil, ↓reduceIte, stackAfter, hpoly,
    hinl, Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    hcells, Array.empty_append, ReaderT.bind]
  simp only [bind, StateT.bind, StateT.get, Except.bind, hba, Array.isEmpty_empty, ↓reduceIte,
    ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, pure]
  rfl

/-- `settleTrailingNested` on a single statement whose one value already holds a value type changes
nothing (`resolveOmitted` sets the type it reads). -/
theorem settle_value (loc : Loc) (j : Instr Loc) (j' : TypedInstr) (v : Cell) (env : ModuleEnv)
    (s : State) (T : IValType) (hcells : j'.info.cells = #[v]) (hv : s.store.get v = .valtype T) :
    ((Control.settleTrailingNested loc [j] [j']).run env).run s = .ok ((), s) := by
  have hr := resolveOmitted_valtype loc v env s T hv
  simp only [ReaderT.run, StateT.run] at hr
  unfold Control.settleTrailingNested
  rcases Bool.eq_false_or_eq_true (Control.nestedBlock j.desc) with hn | hn <;>
  simp [hn, hcells, hr, forIn, ForIn.forIn, List.getLast?_singleton, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run]

/-- **The block seam.** Production `elabBlock` on `do T { j; }`: no label, no parameters, the one
declared result `T` (an integer type), not a loop, with any `expected`. Its result cell is the fresh
cell `s.store.nodes.size` that `declaredResults` makes. The premises:
* `hseq`: the body's `seqWith` run, with the trailing type `elabBlock` computes (`none` exactly
  when `expected` is set and `j` is a nested block), on the state after the result cell and the
  label are pushed, leaves the single value `v` at a reachable end;
* `hlab`: the body leaves the label stack as it found it;
* `hv`, `hc`: `v` and the result cell both hold `T` at the end. -/
theorem elabBlock_value (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) (t : Silmaril.Wasm.IntType) (j : Instr Loc)
    (expected : Option IValType) (env : ModuleEnv) (s s2 : State) (j' : TypedInstr) (v : Cell)
    (L' : LabelInfo)
    (hseq : ((seqWith ei [j] ((if expected.isSome && Control.nestedBlock j.desc then none
        else some (⟨Convert.numType (.int t), none⟩ : IValType)).map (·, ec))).run env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((Control.elabBlock (hooksOf cfg ei ec) none ⟨[], [Convert.numType (.int t)]⟩ false [j]
        expected).run env).run s =
      .ok (([j'], #[s.store.nodes.size]), { s2 with labels := s.labels, reachable := true }) := by
  have hres := resolveValType_int ⟨0, 0⟩ t env s
  have hnew := get_make_new s.store (.valtype ⟨Convert.numType (.int t), none⟩)
  have hcv := checkValues_one (hooksOf cfg ei ec) ⟨0, 0⟩ v s.store.nodes.size env
    { s2 with labels := s.labels, reachable := true } _ (by cases t <;> simp [Convert.numType]) hc hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hres hseq hcv
  simp only [Control.elabBlock, takeArgs, Control.declaredResults, Control.trailingResult,
    Control.trailingResult.synthTrailing, Control.singleResult, hooksOf, List.mapM_cons,
    List.mapM_nil, List.isEmpty_nil, ↓reduceIte, Option.map, List.getLast?_singleton]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hres, fresh, getT, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, Option.getD_none, Option.getD_some]
  have hm1 : (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).1 = s.store.nodes.size :=
    rfl
  rw [hm1] at hnew
  simp only [hm1, hnew, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.get, StateT.pure,
    Except.bind, Except.pure, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
  have hst := settle_value ⟨0, 0⟩ j j' v env s2 _ hcells hv
  simp only [ReaderT.run, StateT.run] at hst
  rcases expected with _ | e <;>
    rcases Bool.eq_false_or_eq_true (Control.nestedBlock j.desc) with hn | hn <;>
    simp only [hn, Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, Bool.false_or, Bool.true_or,
      ↓reduceIte, Option.map] at hseq ⊢ <;>
    simp only [bind, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.get, StateT.pure,
      Except.bind, pure, Except.pure, hnew, hseq, hst, hlab, StateT.modifyGet, checkEnd,
      List.tail_cons, ↓reduceIte] <;>
    simp only [bind, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.get, StateT.pure,
      Except.bind, pure, Except.pure, hcv, Bool.true_or]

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

/-- **Synthesis position** (`expected = none`), production dispatcher: `elabAt` at `n + 1` on
`do T { j; }` runs the control lane, the first registered lane, whose `.block` arm is
`elabBlock`. The body statement is elaborated by `seqWith` with the dispatcher at `n` and the
trailing type `T`. -/
theorem elabAt_block (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (j : Instr Loc) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [j]) (info : Loc) (hints : Hints) (env : ModuleEnv) (s s2 : State)
    (j' : TypedInstr) (v : Cell) (L' : LabelInfo)
    (hseq : ((seqWith (elabAt (configWith fr cd) n) [j]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabAt (configWith fr cd) (n + 1)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j'], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s2 with labels := s.labels, reachable := true }) := by
  have hblk := elabBlock_value (configWith fr cd) (elabAt (configWith fr cd) n)
    (elabCheckedAt (configWith fr cd) n) t j none env s s2 j' v L'
    (by simpa using hseq) hcells hlab hv hc
  simp only [ReaderT.run, StateT.run] at hblk
  have hcfg : (configWith fr cd).lanes = Control.lane :: (configWith fr cd).lanes.tail := rfl
  rw [show elabAt (configWith fr cd) (n + 1)
      (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints) =
    elabDescWith (configWith fr cd) (elabAt (configWith fr cd) n)
      (elabCheckedAt (configWith fr cd) n)
      (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints) from rfl]
  unfold elabDescWith
  rw [hcfg]
  simp only [Instr.desc, Instr.info, Instr.hints, List.forIn_cons, Control.lane,
    Control.elabLane, hbody, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, hblk, pure, ReaderT.pure, StateT.pure, Except.pure]

/-- **Check position** (`expected = some T`), production dispatcher: `elabCheckedAt` at `n + 1`
on `do T { j; }` runs `Control.checked`, the first check mode: `elabBlock` with `expected`, then
`checkWith` of the result cell against `T`. The trailing type is `T`, unless `j` is a nested
block, which synthesizes (`trailingResult`). -/
theorem elabCheckedAt_block (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (j : Instr Loc) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [j]) (info : Loc) (hints : Hints) (env : ModuleEnv) (s s2 : State)
    (j' : TypedInstr) (v : Cell) (L' : LabelInfo)
    (hseq : ((seqWith (elabAt (configWith fr cd) n) [j]
        (if Control.nestedBlock j.desc then none
          else some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run
          env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabCheckedAt (configWith fr cd) (n + 1) ⟨Convert.numType (.int t), none⟩
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j'], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s2 with labels := s.labels, reachable := true }) := by
  have hblk := elabBlock_value (configWith fr cd) (elabAt (configWith fr cd) n)
    (elabCheckedAt (configWith fr cd) n) t j (some ⟨Convert.numType (.int t), none⟩) env s s2 j'
    v L' (by
      rcases Bool.eq_false_or_eq_true (Control.nestedBlock j.desc) with hn | hn <;>
        simpa [hn] using hseq) hcells hlab hv hc
  have hw := checkWith_value
    (hooksOf (configWith fr cd) (elabAt (configWith fr cd) n) (elabCheckedAt (configWith fr cd) n))
    info s.store.nodes.size _ (by cases t <;> simp [Convert.numType]) env
    { s2 with labels := s.labels, reachable := true } hc
  simp only [ReaderT.run, StateT.run] at hblk hw
  have hcfg : (configWith fr cd).checked =
      Control.checked :: (configWith fr cd).checked.tail := rfl
  rw [show elabCheckedAt (configWith fr cd) (n + 1) ⟨Convert.numType (.int t), none⟩
      (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints) =
    elabCheckedDescWith (configWith fr cd) (elabAt (configWith fr cd) n)
      (elabCheckedAt (configWith fr cd) n) ⟨Convert.numType (.int t), none⟩
      (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints) from rfl]
  unfold elabCheckedDescWith
  rw [hcfg]
  simp only [Instr.desc, Instr.info, Instr.hints, List.forIn_cons, Control.checked,
    Control.elabLane, hbody, List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, hblk, pure, ReaderT.pure, StateT.pure, Except.pure]
  simp only [one, annot, Instr.info, List.toList_toArray, Array.toList, ReaderT.pure, pure,
    StateT.pure, Except.pure, hw]

theorem typedAt_cells {e : OpTree} {i : Instr Loc} (h : e.Shaped i) (c : Nat) :
    (e.typedAt i c).info.cells = #[e.cell c] := by
  cases h <;> rfl

theorem holeEvents_shaped {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) :
    (holeEvents i).filter (·.1) = [] := by
  induction hsh with
  | param k x info hints hx =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      iha, ihb]

theorem append_filter_self (l : List Cell) : l ++ l.filter (· ∉ l) = l := by
  have : l.filter (fun x => decide (x ∉ l)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hx]
  simp [this]

/-- The body run of `do T { i; }` for a shaped tree `i`, with any trailing type: one `seqWith`
step (`seqWith_single`) on `elabAt_shaped`, from the state after the result cell `c` and the
label are pushed. The tree's cells start at `c + 1`; at the end both `c` and the tree's value hold
`T`. -/
theorem seq_shaped (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree}
    {i : Instr Loc} (hsh : e.Shaped i) (n : Nat) (hd : e.depth ≤ n)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabAt cfg (n + 1)) [i] tr).run env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([e.typedAt i (s.store.nodes.size + 1)], #[e.cell (s.store.nodes.size + 1)], true),
        { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels }) ∧
      st'.nodes.size = s.store.nodes.size + 1 + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      st'.get (e.cell (s.store.nodes.size + 1)) = .valtype ⟨Convert.numType (.int t), none⟩ ∧
      st'.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 := by
    cases t <;> simp [Convert.numType]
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
  have hinv1 : StoreInv st1 c T := inv_make s.store T hds
  have hs1 : LocalsTyped { s1 with reachable := true, holes := [], blockArgs := #[] } T :=
    fun k => LocalsTyped.transfer hs hds st1 (by omega) hag1 k
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shaped cfg env T hT hsh n hd
    { s1 with reachable := true, holes := [], blockArgs := #[] } hs1 hinv1.1
  have hsz1' : s1.store.nodes.size = c + 1 := hsz1
  simp only [hsz1'] at hrun hsz hinv hag
  have hseq := seqWith_single (elabAt cfg (n + 1)) i tr env s1 _ _ (e.cell (c + 1))
    (holeEvents_shaped hsh) (by cases hsh <;> rfl) (by cases hsh <;> rfl) (by cases hsh <;> rfl)
    (by cases hsh <;> rfl) hrun (typedAt_cells hsh _) rfl rfl
  have hcr := OpTree.cell_range e (c + 1)
  refine ⟨st', ?_, by omega, inv_widen st1 st' c (c + 1) T (by omega) hinv1 hinv
    (fun k hk => hag k hk), (find_bounds st' (c + 1) T hinv _ hcr.1 (by omega)).2.2, ?_, ?_⟩
  · rw [hseq]
    simp only [s1, append_filter_self]
    rfl
  · rw [← get_prefix st1 st' hinv1.1 c (by omega) (by omega)
      (fun k hk => (hag k (by omega)).symm)]
    exact get_make_new s.store (.valtype T)
  · intro k hk
    rw [hag k (by omega), hag1 k hk]

/-- **Representative: a shaped tree body, synthesis position.** With the production
configuration, `do T { i; }` for a shaped operator tree `i` of depth at most `n` elaborates at
fuel `n + 2`, from any state whose parameters `x_0, x_1` are typed `T`. The block's result cell
is the next fresh cell `c`; the tree's cells follow it. -/
theorem elabAt_block_shaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (n : Nat)
    (hd : e.depth ≤ n) (body : Located (List (Instr Loc))) (hbody : body.desc = [i])
    (info : Loc) (hints : Hints) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 2)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[e.typedAt i (s.store.nodes.size + 1)], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + 1 + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  obtain ⟨st', hseq, hsz, hinv, hv, hc, hag⟩ := seq_shaped (configWith fr cd) env t hsh n hd
    (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) (n + 1))) s hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [elabAt_block fr cd (n + 1) t i body hbody info hints env s _ _ _ _ hseq
    (typedAt_cells hsh _) rfl hv hc]

/-- **Representative: a shaped tree body, check position.** The same block checked against its
own type `T` (`elabCheckedAt`, as a function body or a `T`-typed operand is), at fuel `n + 2`:
the same typed block and store. -/
theorem elabCheckedAt_block_shaped (fr : List (String × String × Bool)) (cd : Bool)
    (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (hd : e.depth ≤ n) (body : Located (List (Instr Loc))) (hbody : body.desc = [i])
    (info : Loc) (hints : Hints) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[e.typedAt i (s.store.nodes.size + 1)], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + 1 + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hnb : Control.nestedBlock i.desc = false := by cases hsh <;> rfl
  obtain ⟨st', hseq, hsz, hinv, hv, hc, hag⟩ := seq_shaped (configWith fr cd) env t hsh n hd
    (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) (n + 1))) s hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [elabCheckedAt_block fr cd (n + 1) t i body hbody info hints env s _ _ _ _
    (by simpa [hnb] using hseq) (typedAt_cells hsh _) rfl hv hc]

/-- A `do T { … }` block has no hole event of its own: `count_holes` does not descend into a
block body. -/
theorem holeEvents_block (typ : FuncType) (body : Located (List (Instr Loc))) (info : Loc)
    (hints : Hints) :
    (holeEvents (.mk (.block none typ body) info hints)).filter (·.1) = [] := by
  rw [holeEvents_eq]
  simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]

/-- **Representative: a nested block body, synthesis position.** `do T { do T { i; } }` for a
shaped tree `i` of depth at most `n`, at fuel `n + 3`. The inner block is the outer body's
trailing statement and qualifies (`classifyTrailing`), so `seqWith` checks it against `T`
(`seqWith_single_checked`, `elabCheckedAt_block_shaped`). The outer result cell is `c`, the inner
one `c + 1`, and the tree's cells follow. -/
theorem elabAt_block_nested_shaped (fr : List (String × String × Bool)) (cd : Bool)
    (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (hd : e.depth ≤ n) (ibody : Located (List (Instr Loc))) (hibody : ibody.desc = [i])
    (iinfo : Loc) (ihints : Hints) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ibody) iinfo ihints])
    (info : Loc) (hints : Hints) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
                ⟨[e.typedAt i (s.store.nodes.size + 2)], ibody.loc⟩)
              (annot #[s.store.nodes.size + 1] iinfo) ihints], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + 2 + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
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
  have hinv1 : StoreInv st1 c T := inv_make s.store T hds
  have hs1 : LocalsTyped { s1 with reachable := true, holes := [], blockArgs := #[] } T :=
    fun k => LocalsTyped.transfer hs hds st1 (by omega) hag1 k
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabCheckedAt_block_shaped fr cd env t hsh n hd ibody
    hibody iinfo ihints { s1 with reachable := true, holes := [], blockArgs := #[] } hs1 hinv1.1
  have hsz1' : s1.store.nodes.size = c + 1 := hsz1
  simp only [hsz1'] at hrun hsz hinv hag
  have hseq := seqWith_single_checked (elabAt (configWith fr cd) (n + 2))
    (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ibody) iinfo ihints) T
    (elabCheckedAt (configWith fr cd) (n + 2)) env s1 _ _ (c + 1)
    (holeEvents_block _ _ _ _) rfl rfl rfl rfl hrun rfl rfl rfl
  have hv : st'.get (c + 1) = .valtype T :=
    (find_bounds st' (c + 1) T hinv _ (Nat.le_refl _) (by omega)).2.2
  have hc : st'.get c = .valtype T := by
    rw [← get_prefix st1 st' hinv1.1 c (by omega) (by omega)
      (fun k hk => (hag k (by omega)).symm)]
    exact get_make_new s.store (.valtype T)
  have hblk := elabAt_block fr cd (n + 2) t _ body hbody info hints env s _ _ _ L hseq
    rfl rfl hv hc
  refine ⟨st', ?_, by omega, inv_widen st1 st' c (c + 1) T (by omega) hinv1 hinv
    (fun k hk => hag k hk), ?_⟩
  · rw [hblk]
    simp only [s1, append_filter_self]
    rfl
  · intro k hk
    rw [hag k (by omega), hag1 k hk]

/-- **Representative: a block as an operand.** `a ⊕ do T { i; }` with `⊕` one of `+`, `-`, `*`,
at fuel `n + 3`: the block's synthesis result (`elabAt_block_shaped`) is a single cell holding `T`,
which is what the dispatcher's `binOp` arm (`elabAt_binOp_num`) needs of an operand. The left
operand `a` is arbitrary: its elaboration at fuel `n + 2` gives one cell `ca` holding `T`, from a
state with the parameters still typed `T`. -/
theorem elabAt_binOp_block_shaped (fr : List (String × String × Bool)) (cd : Bool)
    (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (hd : e.depth ≤ n) (op : Located BinOp)
    (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul) (a : Instr Loc)
    (body : Located (List (Instr Loc))) (hbody : body.desc = [i]) (binfo info : Loc)
    (bhints hints : Hints) (s s1 : State) (a' : TypedInstr) (ca : Cell)
    (ha : ((elabAt (configWith fr cd) (n + 2) a).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca])
    (hta : s1.store.get ca = .valtype ⟨Convert.numType (.int t), none⟩)
    (hs : LocalsTyped s1 ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s1.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3)
        (.mk (.binOp op a (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) binfo bhints))
          info hints)).run env).run s =
      .ok (.mk (.binOp op a' (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[e.typedAt i (s1.store.nodes.size + 1)], body.loc⟩)
            (annot #[s1.store.nodes.size] binfo) bhints)) (annot #[ca] info) hints,
        { s1 with store := st', reachable := true, blockArgs := #[], seqUninit := s1.uninit }) ∧
      st'.nodes.size = s1.store.nodes.size + 1 + e.leaves ∧
      StoreInv st' s1.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s1.store.nodes.size → st'.nodes[j]? = s1.store.nodes[j]? := by
  obtain ⟨st', hb, hsz, hinv, hag⟩ := elabAt_block_shaped fr cd env t hsh n hd body hbody binfo
    bhints s1 hs hds
  have hlt : (ca : Nat) < s1.store.nodes.size := lt_size_of_get s1.store ca _ hta
  have hta' : st'.get ca = .valtype ⟨Convert.numType (.int t), none⟩ := by
    have h1 : ca < st'.nodes.size := by rw [hsz]; exact Nat.lt_of_lt_of_le hlt (by omega)
    rw [← get_prefix s1.store st' hds ca hlt h1
      (fun k hk => (hag k (Nat.lt_of_le_of_lt hk hlt)).symm)]
    exact hta
  have htb : st'.get s1.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩ :=
    (find_bounds st' _ _ hinv _ (Nat.le_refl _) (by omega)).2.2
  refine ⟨st', ?_, hsz, hinv, hag⟩
  exact elabAt_binOp_num (configWith fr cd) (n + 2) op a _ info hints env s s1 _ a' _ ca _ _ hop
    (by cases t <;> simp [Convert.numType]) ha hca hb rfl hta' htb

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab
