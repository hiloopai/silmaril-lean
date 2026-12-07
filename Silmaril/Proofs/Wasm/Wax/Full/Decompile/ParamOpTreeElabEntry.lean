module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms

@[expose] public section

/-! # Proofs: production `elabFuncWith` on rotation-free operator-tree bodies

* `holeEvents_wax_noHole`: by induction on `e`, using `holeEvents_eq`, `e.wax` has no hole
  event.
* `seqWith_single`: one `seqWith` iteration on a single statement with no holes, no block
  arguments, not trailing-classified, not stack-polymorphic and not inline. The current
  production `seqWith` is unfolded directly.
* `seqWith_tree`: `seqWith_single` with `elabAt_noRot` at fuel `dispatchFuel`.
* `elabFuncWithBody_tree`: the body continuation. The label push and pop, no retag (the last
  statement is not a block), the stack size, and `checkValues` against the numeric result
  cell (`checkValues_num`).
* `elabFuncWith_noRot`: `Elab.run` of `elabFuncWith` with parameters `x_0, x_1 : vt` and
  result `vt`. The setup gives cells 0, 1 and 2, all roots typed `⟨vt, none⟩`, with no links.

The shared store facts (`get_prefix`, `lt_size_of_get`, `OpTree.cell_range`, …) come from the
`OpTreeElabInt` header. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem holeEvents_wax_noHole (e : OpTree) (he : OpTree.NoRot e) :
    (holeEvents e.wax).filter (·.1) = [] := by
  induction e with
  | param k =>
    rw [holeEvents_eq]
    simp [OpTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Instr.desc, Instr.info,
      holeEvents.prefix, holeEvents.children]
  | bin o a b iha ihb =>
    obtain ⟨h1, h2, ha, hb⟩ := he
    have hA := iha ha
    have hB := ihb hb
    cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
      (rw [holeEvents_eq]
       simp [OpTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc, Instr.ofDesc,
         Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
         hA, hB])

theorem countHoles_wax (e : OpTree) (he : OpTree.NoRot e) : countHoles e.wax = 0 := by
  simp [countHoles, holeEvents_wax_noHole e he]


theorem seqWith_single (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (env : ModuleEnv) (s s' : State) (j' : TypedInstr) (c : Cell)
    (hh : (holeEvents j).filter (·.1) = []) (hargs : statementArgs 0 j.desc = 0)
    (htr : classifyTrailing j.desc = false) (hpoly : stackPolymorphic j.desc = false)
    (hinl : inlineStatement j.desc = false)
    (hj : ((recur j).run env).run { s with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', s'))
    (hcells : j'.info.cells = #[c]) (hholes : s'.holes = []) (hba : s'.blockArgs = #[]) :
    ((seqWith recur [j] trailing).run env).run s =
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
    hargs, htr, Bool.and_false, Bool.false_eq_true,
    List.zip_nil_right]
  simp only [ReaderT.run, StateT.run] at hj
  cases trailing <;>
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
    StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    ReaderT.run, StateT.run, Bool.not_false, hinl, Bool.false_eq_true, ↓reduceIte] <;>
  simp only [hj, hholes, List.isEmpty_nil, ↓reduceIte, stackAfter, hpoly,
    hinl, Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    hcells, Array.empty_append, ReaderT.bind] <;>
  simp only [bind, StateT.bind, StateT.get, Except.bind, hba, Array.isEmpty_empty, ↓reduceIte,
    ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, pure] <;>
  rfl


theorem checkValues_num (h : Hooks) (loc : Loc) (v r : Cell) (env : ModuleEnv) (s : State)
    (vt : ValType) (al al' : Option String) (hnum : vt = .i32 ∨ vt = .i64)
    (hr : s.store.get r = .valtype ⟨vt, al⟩) (hv : s.store.get v = .valtype ⟨vt, al'⟩) :
    ((checkValues h loc #[v] #[r]).run env).run s = .ok ((), s) := by
  rcases hnum with rfl | rfl <;>
  simp [checkValues, checkWith, check, getT, hr, hv, forIn, ForIn.forIn,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]


theorem seqWith_tree (cfg : Config) (env : ModuleEnv) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s T) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith cfg) [e.wax] tr).run env).run s =
        .ok (([e.typed s.store.nodes.size], #[e.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size T ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_noRot cfg env T hT e he 99999 hd
    { s with reachable := true, holes := [], blockArgs := #[] } hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [seqWith_single (elabWith cfg) e.wax tr env s _ _ (e.cell s.store.nodes.size)
    (holeEvents_wax_noHole e he) ?_ ?_ ?_ ?_ hrun (OpTree.typed_cells_noRot e he _) rfl rfl]
  all_goals cases e with
    | param k => rfl
    | bin o a b => cases o <;> rfl


theorem resolveValType_int (loc : Loc) (t : Silmaril.Wasm.IntType) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int t))).run env).run s =
      .ok (⟨Convert.numType (.int t), none⟩, s) := by
  cases t <;>
  simp [resolveValType, resolveValType.go, Convert.numType, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure,
    ReaderT.run, StateT.run]


theorem numType_int (t : Silmaril.Wasm.IntType) :
    Convert.numType (.int t) = .i32 ∨ Convert.numType (.int t) = .i64 := by
  cases t <;> simp [Convert.numType]

theorem elabFuncWithBody_tree (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (loc : Loc) (r : Cell) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ s', ((elabFuncWithBody cfg [Convert.numType (.int t)] [e.wax] loc none #[r]).run env).run
        s =
      .ok ([e.typed s.store.nodes.size], s') := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 := numType_int t
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_tree cfg env _ hT e he hd
    (some (⟨Convert.numType (.int t), none⟩, elabCheckedWith cfg))
    { s with labels := L :: s.labels } hs hds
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
  have hret : ∀ b, retagLastBlock [e.typed s.store.nodes.size] #[e.cell s.store.nodes.size] b #[r]
      = false := by
    intro b; simp [retagLastBlock, divergentInferredBlock, OpTree.typed_cells_noRot e he]
  have hc := OpTree.typed_cells_noRot e he s.store.nodes.size
  -- the two cells the end checks
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype ⟨Convert.numType (.int t), none⟩ := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hv := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    (OpTree.cell_range e _).1 (by have := (OpTree.cell_range e s.store.nodes.size).2; omega)).2.2
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := checkValues_num (hooksOf cfg (elabWith cfg) (elabCheckedWith cfg)) loc
    (e.cell s.store.nodes.size) r env
    { s with store := st', labels := s.labels,
             uninit := s.uninit ++ List.filter (fun x => decide (x ∉ s.uninit)) s.uninit,
             seqUninit := s.uninit, reachable := true, blockArgs := #[] }
    _ none none (numType_int t) hr' hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl⟩



theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem elabFuncWith_noRot (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (loc : Loc) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some (Convert.ident (Convert.localName 0)), Convert.numType (.int t)),
         (some (Convert.ident (Convert.localName 1)), Convert.numType (.int t))]
        [Convert.numType (.int t)] [e.wax] loc none) = .ok ([e.typed 3], st) := by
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
      locals := [((Convert.ident (Convert.localName 1)).desc,
                    { cell := 1, decl := (Convert.ident (Convert.localName 1)).loc }),
                 ((Convert.ident (Convert.localName 0)).desc,
                    { cell := 0, decl := (Convert.ident (Convert.localName 0)).loc })],
      returns := #[2] }
  have hget : ∀ i : Nat, i < 3 → S0.store.get i = v := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hS : LocalsTyped S0 ⟨Convert.numType (.int t), none⟩ := by
    intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · exact ⟨⟨0, (Convert.ident (Convert.localName 0)).loc⟩,
        by simp [S0, Convert.ident, Convert.L, Located.noLoc, localName_zero, localName_one]; rfl,
        hget 0 (by decide), by simp [S0]⟩
    · exact ⟨⟨1, (Convert.ident (Convert.localName 1)).loc⟩,
        by simp [S0, Convert.ident, Convert.L, Located.noLoc, localName_zero, localName_one],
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
  obtain ⟨s', hbody⟩ :=
    elabFuncWithBody_tree cfg fenv t e he hd loc 2 S0 hS hD (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  rw [hbody]
  exact ⟨_, rfl⟩

/-! ## Arbitrary source locations

The same chain for any `i` shaped like `e.wax` (`OpTree.Shaped`): `elabAt_shaped`,
`seqWith_shaped`, `elabFuncWithBody_shaped` and `elabFuncWith_shaped`. The step lemmas are
location-generic, so only the induction is redone. `OpTree.shaped_of_reloc` inverts
equality up to locations (`relocInstr`). The store facts are `OpTreeElabInt`'s exported ones. -/

theorem OpTree.shaped_wax (e : OpTree) (he : OpTree.NoRot e) : e.Shaped e.wax := by
  induction e with
  | param k => exact .param k _ _ _ rfl
  | bin o a b iha ihb =>
    obtain ⟨h1, h2, ha, hb⟩ := he
    cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 |
      exact .bin _ a b _ _ _ _ _ rfl (iha ha) (ihb hb)

theorem OpTree.typedAt_wax (e : OpTree) (he : OpTree.NoRot e) (c : Nat) :
    e.typedAt e.wax c = e.typed c := by
  induction e generalizing c with
  | param k => rfl
  | bin o a b iha ihb =>
    obtain ⟨h1, h2, ha, hb⟩ := he
    cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 |
      (simp only [OpTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc, Instr.ofDesc,
        OpTree.typedAt, OpTree.typed, iha ha, ihb hb])

/-- Inversion: an instruction equal to `e.wax` up to locations is shaped. -/
theorem OpTree.shaped_of_reloc (l : Loc) (e : OpTree) (he : OpTree.NoRot e) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l e.wax) : e.Shaped i := by
  induction e generalizing i with
  | param k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, OpTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i x
    exact .param k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | bin o a b iha ihb =>
    obtain ⟨h1, h2, ha, hb⟩ := he
    obtain ⟨d, info, hints⟩ := i
    cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
      (cases d <;> simp [relocInstr, relocDesc, OpTree.wax, binBody, Convert.intBinOp, Convert.mk,
        Instr.noLoc, Instr.ofDesc] at h) <;>
      (rename_i op ia ib
       have hop := congrArg Located.desc h.1.1
       simp only [relocLocated, Convert.L, Located.noLoc] at hop
       exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ha ia h.1.2.1)
         (ihb hb ib h.1.2.2))


theorem OpTree.typedAt_cells {e : OpTree} {i : Instr Loc} (h : e.Shaped i) (c : Nat) :
    (e.typedAt i c).info.cells = #[e.cell c] := by
  cases h <;> rfl

theorem elabAt_shaped (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s t → StoreDesc s.store →
      ∃ st', ((elabAt cfg (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  induction hsh with
  | param k x info hints hx =>
    intro n _ s hs hd
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype t)).2, ?_, ?_, inv_make _ _ hd, ?_⟩
    · rw [elabAt_get_local cfg n x info hints env s l t hl hlt hu]
      rfl
    · simp [Store.make, OpTree.leaves]
    · intro j hj
      simp only [Store.make]
      rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    intro n hn s hs hd
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [OpTree.depth] at hn; omega⟩
    simp only [OpTree.depth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha m (by omega) s hs hd
    have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb m (by omega) { s with store := st1 } hs1 hi1.1
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ t (by omega) hi1 hi2 hag2
    have hra := OpTree.cell_range a s.store.nodes.size
    have hrb := OpTree.cell_range b (s.store.nodes.size + a.leaves)
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ t hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ t hi2 (b.cell (s.store.nodes.size + a.leaves))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hca := OpTree.typedAt_cells ha s.store.nodes.size
    have hcb := OpTree.typedAt_cells hb (s.store.nodes.size + a.leaves)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.leaves)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size t hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.leaves)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have num := fun (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul) =>
      elabAt_binOp_num cfg (m + 1) op ia ib info hints env s _ _ _ _ _ _ t hop ht hA hca hB hcb
        hta htb
    have int := fun (hop : IntCheckOp op.desc) =>
      elabAt_binOp_int cfg (m + 1) op ia ib info hints env s _ _ _ _ _ _ t hop ht hA hca hB hcb
        hta htb
    simp only [OpTree.typedAt, OpTree.leaves]
    cases o <;> simp [Convert.intBinOp] at hop
    all_goals first
      | (refine ⟨_, int ?_, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
         · rw [← hop]; trivial
         · rw [hmi.2.1]; omega)
      | exact ⟨st2, num (by simp [← hop]), by omega, hi12, hagree⟩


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

theorem seqWith_shaped (cfg : Config) (env : ModuleEnv) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s T) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith cfg) [i] tr).run env).run s =
        .ok (([e.typedAt i s.store.nodes.size], #[e.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size T ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shaped cfg env T hT hsh 99999 hd
    { s with reachable := true, holes := [], blockArgs := #[] } hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [seqWith_single (elabWith cfg) i tr env s _ _ (e.cell s.store.nodes.size)
    (holeEvents_shaped hsh) ?_ ?_ ?_ ?_ hrun (OpTree.typedAt_cells hsh _) rfl rfl]
  all_goals cases hsh <;> rfl

theorem elabFuncWithBody_shaped (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999) (loc : Loc) (r : Cell)
    (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ s', ((elabFuncWithBody cfg [Convert.numType (.int t)] [i] loc none #[r]).run env).run
        s =
      .ok ([e.typedAt i s.store.nodes.size], s') ∧
      s'.store.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv s'.store s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → s'.store.nodes[j]? = s.store.nodes[j]? := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 := numType_int t
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_shaped cfg env _ hT hsh hd
    (some (⟨Convert.numType (.int t), none⟩, elabCheckedWith cfg))
    { s with labels := L :: s.labels } hs hds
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
    intro b; simp [retagLastBlock, divergentInferredBlock, OpTree.typedAt_cells hsh]
  have hc := OpTree.typedAt_cells hsh s.store.nodes.size
  -- the two cells the end checks
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype ⟨Convert.numType (.int t), none⟩ := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hv := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    (OpTree.cell_range e _).1 (by have := (OpTree.cell_range e s.store.nodes.size).2; omega)).2.2
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := checkValues_num (hooksOf cfg (elabWith cfg) (elabCheckedWith cfg)) loc
    (e.cell s.store.nodes.size) r env
    { s with store := st', labels := s.labels,
             uninit := s.uninit ++ List.filter (fun x => decide (x ∉ s.uninit)) s.uninit,
             seqUninit := s.uninit, reachable := true, blockArgs := #[] }
    _ none none (numType_int t) hr' hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hag⟩

theorem elabFuncWith_shaped (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.leaves ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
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
    elabFuncWithBody_shaped cfg fenv t hsh hd loc 2 S0 hS hD (hget 2 (by decide))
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

/-! ## The fuel domain

`elabWith` runs the dispatcher at the fixed fuel `dispatchFuel = 100000`, and each `binOp`
level elaborates its operands at one less fuel. `elabAt_shaped` shows that fuel `n + 1`
suffices for `e.depth ≤ n`. `elabAt_shaped_fails` shows that fuel `n ≤ e.depth` fails: some leaf
is reached at fuel 0. The error then propagates through `binOp` (`elabAt_binOp_err_left`,
`elabAt_binOp_err_right`), `seqWith` (`seqWith_single_err`) and the function entry. So
production elaboration succeeds exactly when `e.depth ≤ 99999` (`elabWith_shaped_iff`,
`elabFuncWith_shaped_iff`). -/

theorem elabAt_binOp_err_left (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State) (err : Diag)
    (ha : ((elabAt cfg n a).run env).run s = .error err) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s = .error err := by
  simp only [ReaderT.run, StateT.run] at ha
  simp only [elabAt, elabDescWith, Instr.desc, Instr.info, Instr.hints, ReaderT.run, StateT.run,
    bind, ReaderT.bind, StateT.bind, Except.bind, ha]

theorem elabAt_binOp_err_right (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 : State) (a' : TypedInstr) (err : Diag)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1))
    (hb : ((elabAt cfg n b).run env).run s1 = .error err) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s = .error err := by
  simp only [ReaderT.run, StateT.run] at ha hb
  simp only [elabAt, elabDescWith, Instr.desc, Instr.info, Instr.hints, ReaderT.run, StateT.run,
    bind, ReaderT.bind, StateT.bind, Except.bind, ha, hb]

theorem elabAt_zero_err (cfg : Config) (i : Instr Loc) (env : ModuleEnv) (s : State) :
    ∃ err, ((elabAt cfg 0 i).run env).run s = .error err := by
  exact ⟨_, rfl⟩


/-- **Fuel domain, the converse**: with fuel at most the depth, production `elabAt` fails. -/
theorem elabAt_shaped_fails (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) :
    ∀ n, n ≤ e.depth → ∀ s, LocalsTyped s t → StoreDesc s.store →
      ∃ err, ((elabAt cfg n i).run env).run s = .error err := by
  induction hsh with
  | param k x info hints hx =>
    intro n hn s _ _
    have : n = 0 := by simp only [OpTree.depth] at hn; omega
    subst this; exact elabAt_zero_err cfg _ env s
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    intro n hn s hs hd
    cases n with
    | zero => exact elabAt_zero_err cfg _ env s
    | succ m =>
      simp only [OpTree.depth] at hn
      by_cases hm : m ≤ a.depth
      · obtain ⟨err, he⟩ := iha m hm s hs hd
        exact ⟨err, elabAt_binOp_err_left cfg m op ia ib info hints env s err he⟩
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := elabAt_shaped cfg env t ht ha m' (by omega) s hs hd
        have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
        obtain ⟨err, hB⟩ := ihb (m' + 1) (by omega) { s with store := st1 } hs1 hi1.1
        exact ⟨err, elabAt_binOp_err_right cfg (m' + 1) op ia ib info hints env s _ _ err hA hB⟩

/-- At production fuel: the dispatcher (`elabWith`, fuel `dispatchFuel = 100000`) succeeds
exactly on rotation-free trees of depth at most `99999`. -/
theorem elabWith_shaped_iff (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (s : State) (hs : LocalsTyped s t) (hd : StoreDesc s.store) :
    (∃ r, ((elabWith cfg i).run env).run s = .ok r) ↔ e.depth ≤ 99999 := by
  constructor
  · intro ⟨r, hr⟩
    rcases Nat.lt_or_ge 99999 e.depth with h | h
    · obtain ⟨err, he⟩ := elabAt_shaped_fails cfg env t ht hsh 100000 (by omega) s hs hd
      have : ((elabWith cfg i).run env).run s = .error err := he
      rw [this] at hr; cases hr
    · exact h
  · intro h
    obtain ⟨st', hrun, -⟩ := elabAt_shaped cfg env t ht hsh 99999 h s hs hd
    exact ⟨_, hrun⟩


theorem seqWith_single_err (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (env : ModuleEnv) (s : State) (err : Diag)
    (hh : (holeEvents j).filter (·.1) = []) (hargs : statementArgs 0 j.desc = 0)
    (htr : classifyTrailing j.desc = false) (hinl : inlineStatement j.desc = false)
    (hj : ((recur j).run env).run { s with reachable := true, holes := [], blockArgs := #[] } =
      .error err) :
    ((seqWith recur [j] trailing).run env).run s = .error err := by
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
    hargs, htr, Bool.and_false, Bool.false_eq_true, List.zip_nil_right]
  simp only [ReaderT.run, StateT.run] at hj
  cases trailing <;>
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
    StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    ReaderT.run, StateT.run, Bool.not_false, hinl, Bool.false_eq_true, ↓reduceIte] <;>
  simp only [hj]


theorem elabFuncWithBody_shaped_err (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : 99999 < e.depth) (loc : Loc)
    (r : Cell) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ err, ((elabFuncWithBody cfg [Convert.numType (.int t)] [i] loc none #[r]).run env).run s =
      .error err := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 := numType_int t
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  obtain ⟨err, hE⟩ := elabAt_shaped_fails cfg env _ hT hsh 100000 (by omega)
    { s with labels := L :: s.labels, reachable := true, holes := [], blockArgs := #[] } hs hds
  have hseq := seqWith_single_err (elabWith cfg) i
    (some (⟨Convert.numType (.int t), none⟩, elabCheckedWith cfg)) env
    { s with labels := L :: s.labels } err (holeEvents_shaped hsh) (by cases hsh <;> rfl)
    (by cases hsh <;> rfl) (by cases hsh <;> rfl) hE
  refine ⟨err, ?_⟩
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := resolveValType_int loc t env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run, StateT.run]
  rw [hseq]

theorem elabFuncWith_shaped_err (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : 99999 < e.depth) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .error st := by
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
  obtain ⟨err, hbody⟩ := elabFuncWithBody_shaped_err cfg fenv t hsh hd loc 2 S0 hS hD
  simp only [ReaderT.run, StateT.run] at hbody
  rw [hbody]
  exact ⟨_, rfl⟩

/-- **Fuel domain of production function elaboration**: on a rotation-free operator-tree body,
`elabFuncWith` succeeds exactly when the tree's depth is at most `99999`. -/
theorem elabFuncWith_shaped_iff (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    (∃ r, Elab.run fenv (elabFuncWith cfg
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok r) ↔ e.depth ≤ 99999 := by
  constructor
  · intro ⟨r, hr⟩
    rcases Nat.lt_or_ge 99999 e.depth with h | h
    · obtain ⟨err, he⟩ := elabFuncWith_shaped_err cfg fenv t hsh h loc x0 x1 hx0 hx1
      rw [he] at hr; cases hr
    · exact h
  · intro h
    obtain ⟨st, hst⟩ :=
      elabFuncWith_shaped cfg fenv t hsh h loc x0 x1 hx0 hx1
    exact ⟨_, hst.1⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
