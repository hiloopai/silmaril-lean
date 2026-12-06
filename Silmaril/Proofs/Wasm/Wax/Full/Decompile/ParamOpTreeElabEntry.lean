module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms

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

The union-find helpers below copy the ones in `ParamOpTreeElabInt`, which are internal to that
topic's proof module. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem lt_of_getElem?_some {α} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with hl | hl
  · exact hl
  · simp [Array.getElem?_eq_none hl] at h

theorem go_desc (st : Store) (hd : StoreDesc st) :
    ∀ c, c < st.nodes.size → ∀ n, c < n →
      (∃ w, st.nodes[Store.find.go st n c]? = some (.root w)) ∧ Store.find.go st n c ≤ c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Store.find.go]
    cases h : st.nodes[c]? with
    | none => exact absurd h (by rw [Array.getElem?_eq_getElem hc]; simp)
    | some nd =>
      cases nd with
      | root w => exact ⟨⟨w, h⟩, Nat.le_refl c⟩
      | link d =>
        have hdc : d < c := hd c d h
        obtain ⟨h1, h2⟩ := ih d hdc (Nat.lt_trans hdc hc) m
          (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))
        exact ⟨h1, Nat.le_trans h2 (Nat.le_of_lt hdc)⟩


theorem go_prefix (st st' : Store) (hd : StoreDesc st) :
    ∀ c, c < st.nodes.size → (∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) →
      ∀ n n', c < n → c < n' → Store.find.go st n c = Store.find.go st' n' c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc hagree n n' hn hn'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', n' = m' + 1 := ⟨n' - 1, by omega⟩
    simp only [Store.find.go]
    rw [← hagree c (Nat.le_refl c)]
    cases h : st.nodes[c]? with
    | none => rfl
    | some nd =>
      cases nd with
      | root w => rfl
      | link d =>
        have hdc : d < c := hd c d h
        exact ih d hdc (Nat.lt_trans hdc hc) (fun i hi => hagree i (Nat.le_trans hi
          (Nat.le_of_lt hdc))) m m' (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))
          (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn'))

theorem get_prefix (st st' : Store) (hd : StoreDesc st) (c : Nat) (hc : c < st.nodes.size)
    (hc' : c < st'.nodes.size) (hagree : ∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) :
    st.get c = st'.get c := by
  have hf : st.find c = st'.find c := go_prefix st st' hd c hc hagree _ _ hc hc'
  have ⟨_, hle⟩ := go_desc st hd c hc st.nodes.size hc
  have hle' : st.find c ≤ c := hle
  unfold Store.get
  rw [← hf, hagree _ hle']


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
    ReaderT.run, StateT.run, Bool.not_false] <;>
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


theorem typed_cells (e : OpTree) (he : OpTree.NoRot e) (c : Nat) :
    (e.typed c).info.cells = #[e.cell c] := by
  cases e with
  | param k => rfl
  | bin o a b =>
    obtain ⟨h1, h2, _, _⟩ := he
    cases o <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem lt_size_of_get' (st : Store) (c : Cell) (t : IValType) (h : st.get c = .valtype t) :
    c < st.nodes.size := by
  rcases Nat.lt_or_ge c st.nodes.size with hc | hc
  · exact hc
  · exfalso
    have hf : st.find c = c := by
      unfold Store.find
      cases hn : st.nodes.size with
      | zero => rfl
      | succ m => simp only [Store.find.go]; rw [Array.getElem?_eq_none (by omega)]
    unfold Store.get at h
    rw [hf, Array.getElem?_eq_none hc] at h
    cases h

theorem cell_range' (e : OpTree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.leaves := by
  induction e generalizing c with
  | param k => simp [OpTree.cell, OpTree.leaves]
  | bin o a b iha ihb =>
    have := iha c
    simp only [OpTree.cell, OpTree.leaves]; omega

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
    (holeEvents_wax_noHole e he) ?_ ?_ ?_ ?_ hrun (typed_cells e he _) rfl rfl]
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
    intro b; simp [retagLastBlock, divergentInferredBlock, typed_cells e he]
  have hc := typed_cells e he s.store.nodes.size
  -- the two cells the end checks
  have hrlt := lt_size_of_get' s.store r _ hr
  have hr' : st'.get r = .valtype ⟨Convert.numType (.int t), none⟩ := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hv := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    (cell_range' e _).1 (by have := (cell_range' e s.store.nodes.size).2; omega)).2.2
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

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
