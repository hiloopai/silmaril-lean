module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: parameter writes, then the value, through `seqWith`, `elabFuncWith` and lowering

See `Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Thms` for the statements.

* `Step` and `Run`: one `seqWith` iteration on a statement with no holes, no block arguments,
  not trailing-classified, not stack-polymorphic and not inline, and a run of them.
* `forIn_run` and `seqWith_run`: `seqWith`'s loop on such a run, by induction over the run. The
  loop body is unfolded once, in `seqWith_run`'s side goal.
* `step_set` and `step_tree`: a write (`elabAt_setShaped`) and the value (`elabAt_shaped`) are
  `Step`s. `run_pw` chains them, widening `StoreInv` over the whole region (`inv_widen`).
* `elabFuncWithBody_pw` and `elabFuncWith_pw` follow the single-tree `elabFuncWithBody_shaped` and
  `elabFuncWith_shaped` (`OpTreeElabEntry`), with `seqWith_pw` in place of `seqWith_shaped`.
* `mapM_pw_code`: `lowerAt_typedSetAt_code` for each write and `lowerWith_typedAt_entry_code` for
  the value. `typedInt_of_storeInv` uses the whole region's base. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- One iteration's statement: no holes, no block arguments, not trailing-classified, not
stack-polymorphic, not inline, and `recur` elaborates it from the iteration's state, leaving no
holes or block arguments. -/
def Step (recur : Instr Loc → ElabM TypedInstr) (env : ModuleEnv) (j : Instr Loc) (σ : State)
    (j' : TypedInstr) (σ' : State) : Prop :=
  (holeEvents j).filter (·.1) = [] ∧ (∀ n, statementArgs n j.desc = 0) ∧
    classifyTrailing j.desc = false ∧ stackPolymorphic j.desc = false ∧
    inlineStatement j.desc = false ∧
    ((recur j).run env).run { σ with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', σ') ∧ σ'.holes = [] ∧ σ'.blockArgs = #[]

/-- A run of statements, each a `Step` from the state the previous one left. -/
def Run (recur : Instr Loc → ElabM TypedInstr) (env : ModuleEnv) :
    List (Instr Loc) → State → List TypedInstr → State → Prop
  | [], σ, outs, σ' => outs = [] ∧ σ' = σ
  | j :: js, σ, outs, σ' =>
    ∃ j' σ1 outs', outs = j' :: outs' ∧ Step recur env j σ j' σ1 ∧
      Run recur env js σ1 outs' σ'

theorem forIn_run {f : Instr Loc × Nat → (Array TypedInstr × Array Cell × Bool) →
      ElabM (ForInStep (Array TypedInstr × Array Cell × Bool))}
    {recur : Instr Loc → ElabM TypedInstr} {env : ModuleEnv}
    (hf : ∀ j k out stack σ j' σ', Step recur env j σ j' σ' →
      f (j, k) (out, stack, false) env σ =
        .ok (.yield (out.push j', stack ++ j'.info.cells, false), σ')) :
    ∀ (body : List (Instr Loc)) σ outs σ', Run recur env body σ outs σ' →
      ∀ m out stack, forIn (body.zipIdx m) (out, stack, false) f env σ =
        .ok ((out ++ outs.toArray, outs.foldl (fun st j' => st ++ j'.info.cells) stack, false),
          σ')
  | [], σ, outs, σ', ⟨ho, hσ⟩, m, out, stack => by subst ho hσ; simp; rfl
  | j :: js, σ, outs, σ', ⟨j', σ1, outs', ho, hs, hr⟩, m, out, stack => by
    subst ho
    simp only [List.zipIdx_cons, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [hf j m out stack σ j' σ1 hs]
    simp only
    rw [forIn_run hf js σ1 outs' σ' hr (m + 1) (out.push j') (stack ++ j'.info.cells)]
    simp

/-- **`seqWith` on a run of simple statements**: the statements' typed forms in order, their
cells as the stack, a reachable end, and the sequencer's scope restoration. -/
theorem seqWith_run (recur : Instr Loc → ElabM TypedInstr)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (env : ModuleEnv)
    (body : List (Instr Loc)) (s : State) (outs : List TypedInstr) (σ' : State)
    (hrun : Run recur env body { s with reachable := true } outs σ') :
    ((seqWith recur body tr).run env).run s =
      .ok ((outs, outs.foldl (fun st j' => st ++ j'.info.cells) #[], true),
        { σ' with holes := s.holes, blockArgs := #[], locals := s.locals,
                  seqUninit := σ'.uninit,
                  uninit := s.uninit ++ σ'.uninit.filter (· ∉ s.uninit) }) := by
  unfold seqWith
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  rw [forIn_run ?hf body _ outs σ' hrun 0 #[] #[]]
  case hf =>
    intro j k out stack σ j' σ1 hst
    obtain ⟨hh, hargs, htr, hpoly, hinl, hj, hholes, hba⟩ := hst
    have hc : countHoles j = 0 := by simp [countHoles, hh]
    have hlocs : List.filterMap (fun x : Bool × Loc => if x.1 = true then some x.2 else none)
        (holeEvents j) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro x hx
      have : x.1 = false := by
        by_cases h : x.1 = true
        · have : x ∈ (holeEvents j).filter (·.1) := List.mem_filter.2 ⟨hx, by simp [h]⟩
          rw [hh] at this; cases this
        · simpa using h
      simp [this]
    simp only [ReaderT.run, StateT.run] at hj
    simp only [hc, hlocs, hargs, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, htr, Bool.and_false,
      Bool.false_eq_true, List.zip_nil_right, Bool.not_false]
    cases tr <;>
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
      StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      ReaderT.run, StateT.run, Bool.not_false] <;>
    simp only [hj, hholes, hba, List.isEmpty_nil, Array.isEmpty_empty, ↓reduceIte, stackAfter,
      hpoly, hinl, Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ReaderT.bind] <;>
    simp only [bind, StateT.bind, StateT.get, Except.bind, hba, Array.isEmpty_empty, ↓reduceIte,
      ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, pure]
  simp

theorem holeEvents_setShaped {k : Fin 2} {e : OpTree} {j : Instr Loc} (h : e.SetShaped k j) :
    (holeEvents j).filter (·.1) = [] := by
  obtain ⟨x, v, info, hints, rfl, -, hv⟩ := h
  rw [holeEvents_eq]
  simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children,
    ParamOpTreeElabEntry.holeEvents_shaped hv]

/-- A write is a `Step`. -/
theorem step_set (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {k : Fin 2} {e : OpTree} {j : Instr Loc}
    (hsh : e.SetShaped k j) (hd : e.depth ≤ 99997) (σ : State)
    (hs : LocalsTyped σ ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc σ.store) :
    ∃ st', Step (elabWith (configWith fr cd)) env j σ (e.typedSetAt j σ.store.nodes.size)
        { σ with reachable := true, holes := [], blockArgs := #[], store := st' } ∧
      st'.nodes.size = σ.store.nodes.size + e.leaves ∧
      StoreInv st' σ.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ i, i < σ.store.nodes.size → st'.nodes[i]? = σ.store.nodes[i]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_setShaped fr cd env t hsh 99997 hd
    { σ with reachable := true, holes := [], blockArgs := #[] } hs hds
  refine ⟨st', ⟨holeEvents_setShaped hsh, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, hsz, hinv,
    hag⟩ <;>
    (obtain ⟨x, v, info, hints, rfl, -, -⟩ := hsh) <;> first | (intro; rfl) | rfl

/-- The value is a `Step`. -/
theorem step_tree (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree}
    {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999) (σ : State)
    (hs : LocalsTyped σ ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc σ.store) :
    ∃ st', Step (elabWith cfg) env i σ (e.typedAt i σ.store.nodes.size)
        { σ with reachable := true, holes := [], blockArgs := #[], store := st' } ∧
      st'.nodes.size = σ.store.nodes.size + e.leaves ∧
      StoreInv st' σ.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < σ.store.nodes.size → st'.nodes[j]? = σ.store.nodes[j]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shaped cfg env _
    (ParamOpTreeElabEntry.numType_int t) hsh 99999 hd
    { σ with reachable := true, holes := [], blockArgs := #[] } hs hds
  refine ⟨st', ⟨ParamOpTreeElabEntry.holeEvents_shaped hsh, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩,
    hsz, hinv, hag⟩ <;> cases hsh <;> first | (intro; rfl) | rfl

theorem pwLeaves_cons (w : Fin 2 × OpTree) (ws : List (Fin 2 × OpTree)) :
    pwLeaves (w :: ws) = w.2.leaves + pwLeaves ws := by simp [pwLeaves]

/-- **The writes, then the value**, as a `Run` of the production dispatcher. -/
theorem run_pw (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ (fun w j => w.2.SetShaped w.1 j) ws js)
    (hdw : ∀ w ∈ ws, w.2.depth ≤ 99997) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999) :
    ∀ σ : State, LocalsTyped σ ⟨Convert.numType (.int t), none⟩ → StoreDesc σ.store →
      ∃ st', Run (elabWith (configWith fr cd)) env (js ++ [i]) σ
          (pwTypedSets ws js σ.store.nodes.size ++
            [e.typedAt i (σ.store.nodes.size + pwLeaves ws)])
          { σ with reachable := true, holes := [], blockArgs := #[], store := st' } ∧
        st'.nodes.size = σ.store.nodes.size + pwLeaves ws + e.leaves ∧
        StoreInv st' σ.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
        ∀ j, j < σ.store.nodes.size → st'.nodes[j]? = σ.store.nodes[j]? := by
  induction hjs with
  | nil =>
    intro σ hs hds
    obtain ⟨st', hst, hsz, hinv, hag⟩ := step_tree (configWith fr cd) env t hsh hd σ hs hds
    refine ⟨st', ⟨_, _, [], rfl, hst, rfl, rfl⟩, by simp [pwLeaves, hsz], hinv, hag⟩
  | @cons w j ws js hwj hrest ih =>
    intro σ hs hds
    obtain ⟨st1, hst, hsz1, hinv1, hag1⟩ :=
      step_set fr cd env t hwj (hdw w (by simp)) σ hs hds
    let σ1 : State := { σ with reachable := true, holes := [], blockArgs := #[], store := st1 }
    have hs1 : LocalsTyped σ1 ⟨Convert.numType (.int t), none⟩ :=
      LocalsTyped.transfer (s := { σ with reachable := true, holes := [], blockArgs := #[] }) hs
        hds st1 (show σ.store.nodes.size ≤ st1.nodes.size by omega) hag1
    obtain ⟨st2, hrun, hsz2, hinv2, hag2⟩ :=
      ih (fun w' hw' => hdw w' (by simp [hw'])) σ1 hs1 hinv1.1
    have h1 : σ1.store.nodes.size = σ.store.nodes.size + w.2.leaves := hsz1
    refine ⟨st2, ⟨_, σ1, _, rfl, hst, ?_⟩, ?_, ?_, ?_⟩
    · rw [h1, Nat.add_assoc, ← pwLeaves_cons] at hrun
      exact hrun
    · rw [hsz2, h1, pwLeaves_cons]; omega
    · exact inv_widen st1 st2 _ _ _ (by omega) hinv1 (h1 ▸ hinv2)
        (fun i hi => hag2 i (by rw [h1]; exact hi))
    · intro i hi
      rw [hag2 i (by rw [h1]; omega), hag1 i hi]

theorem foldl_pwTypedSets (ws : List (Fin 2 × OpTree)) (js : List (Instr Loc)) (c : Nat)
    (st : Array Cell) :
    (pwTypedSets ws js c).foldl (fun st j' => st ++ j'.info.cells) st = st := by
  induction ws generalizing js c st with
  | nil => simp [pwTypedSets]
  | cons w ws ih =>
    cases js with
    | nil => simp [pwTypedSets]
    | cons j js =>
      simp only [pwTypedSets, List.foldl_cons]
      have : (w.2.typedSetAt j c).info.cells = #[] := by
        unfold OpTree.typedSetAt; split <;> rfl
      rw [this, Array.append_empty, ih]

/-- **`seqWith` on the writes, then the value.** -/
theorem seqWith_pw (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ (fun w j => w.2.SetShaped w.1 j) ws js)
    (hdw : ∀ w ∈ ws, w.2.depth ≤ 99997) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith (configWith fr cd)) (js ++ [i]) tr).run env).run s =
        .ok ((pwTypedSets ws js s.store.nodes.size ++
            [e.typedAt i (s.store.nodes.size + pwLeaves ws)],
          #[e.cell (s.store.nodes.size + pwLeaves ws)], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + pwLeaves ws + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ :=
    run_pw fr cd env t hjs hdw hsh hd { s with reachable := true } hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [seqWith_run _ tr env _ s _ _ hrun]
  simp only [List.foldl_append, foldl_pwTypedSets, List.foldl_cons, List.foldl_nil,
    ParamOpTreeElabEntry.OpTree.typedAt_cells hsh, Array.empty_append]

theorem elabFuncWithBody_pw (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ (fun w j => w.2.SetShaped w.1 j) ws js)
    (hdw : ∀ w ∈ ws, w.2.depth ≤ 99997)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999) (loc : Loc) (r : Cell)
    (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ s', ((elabFuncWithBody (configWith fr cd) [Convert.numType (.int t)] (js ++ [i]) loc none
        #[r]).run env).run s =
      .ok (pwTypedSets ws js s.store.nodes.size ++
          [e.typedAt i (s.store.nodes.size + pwLeaves ws)], s') ∧
      s'.store.nodes.size = s.store.nodes.size + pwLeaves ws + e.leaves ∧
      StoreInv s'.store s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → s'.store.nodes[j]? = s.store.nodes[j]? := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 :=
    ParamOpTreeElabEntry.numType_int t
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_pw fr cd env t hjs hdw hsh hd
    (some (⟨Convert.numType (.int t), none⟩, elabCheckedWith (configWith fr cd)))
    { s with labels := L :: s.labels } hs hds
  simp only at hsz hinv hag
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := ParamOpTreeElabEntry.resolveValType_int loc t env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run,
    StateT.run]
  rw [hseq]
  have hret : ∀ b,
      retagLastBlock (pwTypedSets ws js s.store.nodes.size ++
        [e.typedAt i (s.store.nodes.size + pwLeaves ws)])
        #[e.cell (s.store.nodes.size + pwLeaves ws)] b #[r] = false := by
    intro b
    simp [retagLastBlock, divergentInferredBlock, ParamOpTreeElabEntry.OpTree.typedAt_cells hsh]
  -- the two cells the end checks
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype ⟨Convert.numType (.int t), none⟩ := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hv := (find_bounds st' s.store.nodes.size _ hinv
    (e.cell (s.store.nodes.size + pwLeaves ws))
    (by have := (OpTree.cell_range e (s.store.nodes.size + pwLeaves ws)).1; omega)
    (by have := (OpTree.cell_range e (s.store.nodes.size + pwLeaves ws)).2; omega)).2.2
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := ParamOpTreeElabEntry.checkValues_num (hooksOf (configWith fr cd)
    (elabWith (configWith fr cd)) (elabCheckedWith (configWith fr cd))) loc
    (e.cell (s.store.nodes.size + pwLeaves ws)) r env
    { s with store := st', labels := s.labels,
             uninit := s.uninit ++ List.filter (fun x => decide (x ∉ s.uninit)) s.uninit,
             seqUninit := s.uninit, reachable := true, blockArgs := #[] }
    _ none none (ParamOpTreeElabEntry.numType_int t) hr' hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hag⟩


theorem elabFuncWith_pw (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ (fun w j => w.2.SetShaped w.1 j) ws js)
    (hdw : ∀ w ∈ ws, w.2.depth ≤ 99997)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (js ++ [i]) loc none) =
        .ok (pwTypedSets ws js 3 ++ [e.typedAt i (3 + pwLeaves ws)], st) ∧
      st.nodes.size = 3 + pwLeaves ws + e.leaves ∧
      StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) := by
  have hres := fun l s => ParamOpTreeElabEntry.resolveValType_int l t fenv s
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
        by simp [S0, hx0, hx1, ParamOpTreeElabEntry.localName_zero,
          ParamOpTreeElabEntry.localName_one]; rfl,
        hget 0 (by decide), by simp [S0]⟩
    · exact ⟨⟨1, x1.loc⟩,
        by simp [S0, hx0, hx1, ParamOpTreeElabEntry.localName_zero,
          ParamOpTreeElabEntry.localName_one],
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
    elabFuncWithBody_pw fr cd fenv t hjs hdw hsh hd loc 2 S0 hS hD (hget 2 (by decide))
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

theorem mapM_cons_ok (f : TypedInstr → Lower.LowerM (List Target.TInstr)) (x : TypedInstr)
    (xs : List TypedInstr) (T : Typing) (st : Lower.LState) (r : List Target.TInstr)
    (rs : List (List Target.TInstr))
    (h : ((f x).run T).run st = .ok (r, st)) (hs : ((xs.mapM f).run T).run st = .ok (rs, st)) :
    (((x :: xs).mapM f).run T).run st = .ok (r :: rs, st) := by
  simp only [ReaderT.run, StateT.run] at h hs
  simp [List.mapM_cons, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h, hs]

theorem setReady_setShaped {w : Fin 2 × OpTree} {j : Instr Loc} (h : PwSetReady w j) :
    w.2.SetShaped w.1 j := by
  obtain ⟨x, v, info, hints, rfl, hx, hv, -, -⟩ := h
  exact ⟨x, v, info, hints, rfl, hx, hv⟩

/-- **Lowering the typed body**, from the function-entry state of `treeSign t`: each write's
code and `local.set $x_k`, then the value's code. The typing facts come from `StoreInv` on the
store the elaboration left. -/
theorem mapM_pw_code (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ PwSetReady ws js) (hdw : ∀ w ∈ ws, w.2.depth < 99999)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hnh : e.NoHints i)
    (hd : e.depth < Lower.dispatchFuel) (base c : Nat) (hbc : base ≤ c)
    (hinv : StoreInv S base ⟨Convert.numType (.int t), none⟩)
    (hsize : c + pwLeaves ws + e.leaves ≤ S.nodes.size) :
    (((pwTypedSets ws js c ++ [e.typedAt i (c + pwLeaves ws)]).mapM
        (Lower.lowerWith lanes)).run ⟨S, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ws.map (fun w => w.2.tcode t ++ [.localSet (.id (Convert.localName w.1.val))]) ++
          [e.tcode t], Fragment.lowerEntry none (treeSign t).params) := by
  induction hjs generalizing c with
  | nil =>
    simp only [pwTypedSets, List.nil_append, List.map_nil, pwLeaves, List.sum_nil,
      Nat.add_zero] at hsize ⊢
    exact ParamOpTreeCode.mapM_singleton _ _ _ _ _ (lowerWith_typedAt_entry_code lanes _ t e i c hd
      hsh (typedInt_of_storeInv _ t base e i c hsh hinv hbc hsize) hnh)
  | @cons w j ws js hwj hrest ih =>
    obtain ⟨x, v, inf, hints, rfl, hx, hv, hhs, hvh⟩ := hwj
    have hl : pwLeaves (w :: ws) = w.2.leaves + pwLeaves ws := by simp [pwLeaves]
    rw [hl] at hsize
    simp only [pwTypedSets, List.cons_append, List.map_cons]
    refine mapM_cons_ok _ _ _ _ _ _ _ ?_ ?_
    · exact lowerAt_typedSetAt_code lanes _ _ t (lowerEntry_treeSign_lookup t) 99999 w.2 x v inf
        hints hx hhs c (hdw w (by simp)) hv
        (typedInt_of_storeInv _ t base w.2 v c hv hinv hbc
          (show c + w.2.leaves ≤ S.nodes.size by omega)) hvh
    · have h := ih (fun w' hw' => hdw w' (by simp [hw'])) (c + w.2.leaves) (by omega)
        (by omega)
      rwa [show c + w.2.leaves + pwLeaves ws = c + (w.2.leaves + pwLeaves ws) by omega] at h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab
