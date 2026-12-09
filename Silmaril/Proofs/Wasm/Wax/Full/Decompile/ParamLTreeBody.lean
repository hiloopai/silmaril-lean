module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundModuleReloc
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: a declared-local body with `LTree` writes and value

See `Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeBody.Thms`. Adapted from `ParamDSeqElab` (#9321)
and `ParamDLocalElab` (#9315). Each write's value and the final value are `LTree`s, elaborated by
`elabAt_shapedL` (#9379) under `LocalsTypedN`, which `DInv` provides (`localsTypedN_of_dInv`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab (Step Run)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab

theorem checked_none_shapedL (fr : List (String × String × Bool)) (cd : Bool) (T : IValType)
    {m : Nat} {e : LTree m} {i : Instr Loc} (hsh : e.Shaped i) :
    ∀ ck ∈ (configWith fr cd).checked, ∀ hooks env σ,
      ck hooks T i env σ = .ok (none, σ) := by
  intro ck hck hooks env σ
  simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hck
  rcases hck with rfl | rfl | rfl <;> cases hsh <;> rfl

theorem elabCheckedAt_shapedL (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {m : Nat} {e : LTree m} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (hd : e.depth ≤ n) (s : State)
    (hs : LocalsTypedN s ⟨Convert.numType (.int t), none⟩ m) (hds : StoreDesc s.store) :
    ∃ st', ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩ i).run
        env).run s = .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shapedL (configWith fr cd) env _
    (ParamOpTreeElabEntry.numType_int t) hsh n hd s hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  simp only [elabCheckedAt, elabCheckedDescWith, ReaderT.run, StateT.run, bind, ReaderT.bind,
    StateT.bind, Except.bind]
  rw [ParamPwSetElab.forIn_const (configWith fr cd).checked _ (none, ()) env ?hf s]
  case hf =>
    intro ck hck σ0
    simp only [ReaderT.bind, bind, StateT.bind, Except.bind]
    rw [checked_none_shapedL fr cd _ hsh ck hck _ env σ0]
    rfl
  simp only [ReaderT.run, StateT.run] at hrun
  simp only [ReaderT.bind, StateT.bind, bind, Except.bind]
  rw [hrun]
  have hc := LTree.typedAt_cells hsh s.store.nodes.size
  have hv := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    (LTree.cell_range e _).1 (by have := (LTree.cell_range e s.store.nodes.size).2; omega)).2.2
  simp only [one, hc, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure]
  have hcw := fun h => ParamPwSetElab.checkWith_num h i.info (e.cell s.store.nodes.size) env
    { s with store := st' } _ none (ParamOpTreeElabEntry.numType_int t) hv
  simp only [ReaderT.run, StateT.run] at hcw
  rw [hcw]

theorem elabAt_setLocalL (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {m k : Nat} {e : LTree m} {j : Instr Loc}
    (hsh : e.SetLocal k j) (n : Nat) (hd : e.depth ≤ n) (s : State)
    (hs : LocalsTypedN s ⟨Convert.numType (.int t), none⟩ m) (hds : StoreDesc s.store)
    (l : LocalInfo) (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size,
          { s with store := st', uninit := s.uninit.erase l.cell }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  obtain ⟨x, v, info, hints, rfl, hx, hv, -, -⟩ := hsh
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabCheckedAt_shapedL fr cd env t hv n hd s hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  have hres : ∀ σ : State, σ.locals = s.locals →
      resolveVariable x env σ = .ok (.local_ l, σ) := by
    intro σ hσ
    simp only [resolveVariable, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, hσ, hx, hl, pure,
      ReaderT.pure, StateT.pure, Except.pure]
  simp only [ReaderT.run, StateT.run] at hrun ⊢
  rw [show elabAt (configWith fr cd) (n + 3) (.mk (.set x none v) info hints) =
      elabDescWith (configWith fr cd) (elabAt (configWith fr cd) (n + 2))
        (elabCheckedAt (configWith fr cd) (n + 2)) (.mk (.set x none v) info hints) from rfl]
  unfold elabDescWith
  dsimp only [Instr.desc, Instr.info, Instr.hints]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [hres s rfl]
  simp only [getT, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
    Except.pure, hlt, liftM, monadLift, MonadLift.monadLift, bind, ReaderT.bind, StateT.bind,
    Except.bind, Option.isNone_none, ite_true, hooksOf]
  rw [hrun]
  have hc := LTree.typedAt_cells hv s.store.nodes.size
  have hvc := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    (LTree.cell_range e _).1 (by have := (LTree.cell_range e s.store.nodes.size).2; omega)).2.2
  simp only [one, hc]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, Array.size_singleton,
    bne_self_eq_false, Bool.false_eq_true, ite_false, Array.getElem_singleton]
  rw [hres { s with store := st' } rfl]
  simp only [ReaderT.bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, monadLift, MonadLift.monadLift, bind, pure, Except.pure]
  have hcw := fun h loc => ParamPwSetElab.checkWith_num h loc (e.cell s.store.nodes.size) env
    { s with store := st', uninit := s.uninit.erase l.cell } _ none
    (ParamOpTreeElabEntry.numType_int t) hvc
  simp only [ReaderT.run, StateT.run] at hcw
  rw [hcw]
  rfl

theorem lowerAt_typedSetLocalL (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (t : Silmaril.Wasm.IntType)
    {m : Nat} (hloc : ∀ k : Fin m,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (n : Nat) {k : Nat} (e : LTree m) (x : Ident) (v : Instr Loc) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k) (w : String)
    (hw : st.locals.lookup (Convert.localName k) = some w)
    (hhs : Lower.Hints.isEmpty hints = true)
    (c : Nat) (hd : e.depth < n) (hs : e.Shaped v) (hty : e.TypedInt T t v c)
    (hh : e.NoHints v) :
    ((Lower.lowerAt lanes (n + 1) (e.typedSetAt (.mk (.set x none v) info hints) c)).run T).run
        st = .ok (e.tcode t ++ [.localSet (.id w)], st) := by
  have hrv := lowerAt_typedAt_codeL lanes T st t hloc n e v c hd hs hty hh
  simp only [ReaderT.run, StateT.run] at hrv ⊢
  rw [show Lower.lowerAt lanes (n + 1) (e.typedSetAt (.mk (.set x none v) info hints) c) =
      (do
        let code ← Lower.lowerDescWith lanes (Lower.lowerAt lanes n)
          (e.typedSetAt (.mk (.set x none v) info hints) c)
        Lower.liftE (Lower.attachHintsLast (← read).info.remap hints code)) from rfl]
  unfold Lower.lowerDescWith
  simp only [LTree.typedSetAt, Instr.desc, bind, ReaderT.bind, StateT.bind, Except.bind, read,
    readThe, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, hrv, hx, hw]
  simp [Lower.liftE, Lower.attachHintsLast, hhs, ReaderT.bind, StateT.bind, Except.bind, bind,
    pure, ReaderT.pure, StateT.pure, Except.pure, monadLift, MonadLift.monadLift, liftM]

theorem setLocalL_of_reloc (l : Loc) (k : Nat) {m : Nat} (e : LTree m)
    (he : e.NoRot) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l
      (Convert.mk (.set (Convert.ident (Convert.localName k)) none e.wax))) :
    e.SetLocal k j := by
  have hh := Param.BoundModuleRelocP.hints_of_reloc (d := .set (Convert.ident
    (Convert.localName k)) none e.wax) h
  obtain ⟨d, info, hints⟩ := j
  simp only [Convert.mk, Instr.noLoc, relocInstr] at h
  injection h with hd _ _
  cases d <;> simp only [relocDesc, reduceCtorEq] at hd
  rename_i x op v
  injection hd with hx hop hv
  cases op with
  | some _ => simp at hop
  | none =>
    refine ⟨x, v, info, hints, rfl, ?_, LTree.shaped_of_reloc l e he v hv, hh,
      LTree.noHints_of_reloc l e v he hv⟩
    simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hx

theorem localsTypedN_of_dInv {t : Silmaril.Wasm.IntType} {m base : Nat} {σ : State}
    (h : DInv t m base σ) : LocalsTypedN σ (dInvT t) m := fun k =>
  let ⟨l, hl, hg⟩ := h.2.2.2 k.val k.isLt
  ⟨l, hl, hg, by rw [h.1]; simp⟩

theorem holeEvents_shapedL {m : Nat} {e : LTree m} {i : Instr Loc} (hsh : e.Shaped i) :
    (holeEvents i).filter (·.1) = [] := by
  induction hsh with
  | «local» k x info hints hx =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      iha, ihb]

theorem ltLeaves_cons {m : Nat} (w : Nat × LTree m) (ws : List (Nat × LTree m)) :
    ltLeaves (w :: ws) = w.2.leaves + ltLeaves ws := by simp [ltLeaves]

/-- An `LTree` write to a visible local is a `Step`, and keeps `DInv`. -/
theorem step_setL (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {m base k : Nat} (hk : k < m) {e : LTree m}
    {j : Instr Loc} (hsh : e.SetLocal k j) (hd : e.depth ≤ 99997) (σ : State)
    (hI : DInv t m base σ) :
    ∃ σ', Step (elabWith (configWith fr cd)) env j σ
        (e.typedSetAt j σ.store.nodes.size) σ' ∧
      DInv t m base σ' ∧ σ'.store.nodes.size = σ.store.nodes.size + e.leaves ∧
      Ext σ.store σ'.store ∧ σ'.labels = σ.labels := by
  obtain ⟨l, hl, hlt⟩ := hI.2.2.2 k hk
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_setLocalL fr cd env t hsh 99997 hd
    { σ with reachable := true, holes := [], blockArgs := #[] } (localsTypedN_of_dInv hI)
    hI.2.1.1 l hl hlt
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, ?_, hsz,
    ⟨by rw [hsz]; exact Nat.le_add_right _ _, hag⟩, rfl⟩
  · obtain ⟨x, v, info, hints, rfl, -, hv, -, -⟩ := hsh
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, holeEvents_shapedL hv]
  all_goals try (obtain ⟨x, v, info, hints, rfl, -, -, -, -⟩ := hsh; first | (intro; rfl) | rfl)
  · exact dInv_extend hI (by simp [hI.1]) rfl hinv (by rw [hsz]; exact Nat.le_add_right _ _) hag

/-- **The `LTree` writes**, each to a visible local, as a `Run`. -/
theorem run_setsL (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {m base : Nat} :
    ∀ (ws : List (Nat × LTree m)) (js : List (Instr Loc)) (σ : State),
      List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js →
      (∀ w ∈ ws, w.1 < m ∧ w.2.depth ≤ 99997) → DInv t m base σ →
      ∃ σ', Run (elabWith (configWith fr cd)) env js σ
          (ltTypedSets ws js σ.store.nodes.size) σ' ∧ DInv t m base σ' ∧
        σ'.store.nodes.size = σ.store.nodes.size + ltLeaves ws ∧ Ext σ.store σ'.store ∧
        σ'.labels = σ.labels
  | [], [], σ, .nil, _, hI => ⟨σ, ⟨rfl, rfl⟩, hI, by simp [ltLeaves], ext_refl _, rfl⟩
  | w :: ws, j :: js, σ, .cons hwj hrest, hw, hI => by
    obtain ⟨σ1, hst, hI1, hsz1, he1, hl1⟩ :=
      step_setL fr cd env t (hw w (by simp)).1 hwj (hw w (by simp)).2 σ hI
    obtain ⟨σ2, hrun, hI2, hsz2, he2, hl2⟩ := run_setsL fr cd env t ws js σ1 hrest
      (fun w' hw' => hw w' (by simp [hw'])) hI1
    refine ⟨σ2, ⟨_, σ1, _, rfl, hst, ?_⟩, hI2, by rw [hsz2, hsz1, ltLeaves_cons]; omega,
      ext_trans he1 he2, hl2.trans hl1⟩
    rw [hsz1] at hrun
    exact hrun

/-- The `LTree` value is a `Step`; its cell holds `dInvT t`. -/
theorem step_valueL (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {m base : Nat}
    {e : LTree m} {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999) (σ : State)
    (hI : DInv t m base σ) :
    ∃ σ', Step (elabWith cfg) env i σ (e.typedAt i σ.store.nodes.size) σ' ∧
      DInv t m base σ' ∧ σ'.store.nodes.size = σ.store.nodes.size + e.leaves ∧
      σ'.store.get (e.cell σ.store.nodes.size) = .valtype (dInvT t) ∧ Ext σ.store σ'.store ∧
      σ'.labels = σ.labels := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shapedL cfg env _
    (ParamOpTreeElabEntry.numType_int t) hsh 99999 hd
    { σ with reachable := true, holes := [], blockArgs := #[] } (localsTypedN_of_dInv hI)
    hI.2.1.1
  simp only at hsz hinv hag
  have hv := (find_bounds st' σ.store.nodes.size _ hinv (e.cell σ.store.nodes.size)
    (LTree.cell_range e _).1 (by have := (LTree.cell_range e σ.store.nodes.size).2; omega)).2.2
  refine ⟨_, ⟨holeEvents_shapedL hsh, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, ?_, hsz, hv,
    ⟨by rw [hsz]; exact Nat.le_add_right _ _, hag⟩, rfl⟩
  all_goals try (cases hsh <;> first | (intro; rfl) | rfl)
  · exact dInv_extend hI hI.1 rfl hinv (by rw [hsz]; exact Nat.le_add_right _ _) hag

theorem foldl_ltTypedSets {m : Nat} (ws : List (Nat × LTree m)) (js : List (Instr Loc))
    (c : Nat) (st : Array Cell) :
    (ltTypedSets ws js c).foldl (fun st j' => st ++ j'.info.cells) st = st := by
  induction ws generalizing js c st with
  | nil => simp [ltTypedSets]
  | cons w ws ih =>
    cases js with
    | nil => simp [ltTypedSets]
    | cons j js =>
      simp only [ltTypedSets, List.foldl_cons]
      have : (w.2.typedSetAt j c).info.cells = #[] := by
        unfold LTree.typedSetAt; split <;> rfl
      rw [this, Array.append_empty, ih]

/-- **`seqWith` on a declared-local body with `LTree` writes and value.** -/
theorem seqWith_dl (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (base : Nat)
    (s : State) (hI : DInv t 2 base s) :
    ∃ σ', ((seqWith (elabWith (configWith fr cd)) (ds ++ js ++ [i]) tr).run env).run s =
        .ok ((ds.map typedDeclAt ++ ltTypedSets ws js (s.store.nodes.size + nl) ++
            [e.typedAt i (s.store.nodes.size + nl + ltLeaves ws)],
          #[e.cell (s.store.nodes.size + nl + ltLeaves ws)], true), σ') ∧
      σ'.store.nodes.size = s.store.nodes.size + nl + ltLeaves ws + e.leaves ∧
      StoreInv σ'.store base (dInvT t) ∧ Ext s.store σ'.store ∧
      σ'.store.get (e.cell (s.store.nodes.size + nl + ltLeaves ws)) = .valtype (dInvT t) ∧
      σ'.labels = s.labels := by
  rw [dDeclIdx_eq] at hds
  obtain ⟨σ1, hr1, hI1, hsz1, he1, hl1⟩ :=
    run_decls (configWith fr cd) env t base nl 2 ds { s with reachable := true } hds hI
  obtain ⟨σ2, hr2, hI2, hsz2, he2, hl2⟩ := run_setsL fr cd env t ws js σ1 hjs hw hI1
  obtain ⟨σ3, hst3, hI3, hsz3, hg3, he3, hl3⟩ :=
    step_valueL (configWith fr cd) env t hsh hd σ2 hI2
  have hrun := run_append _ _ _ _ _ _ _ hr1 (run_append _ _ _ _ _ _ _ hr2
    (show Run (elabWith (configWith fr cd)) env [i] σ2 [e.typedAt i σ2.store.nodes.size] σ3
      from ⟨_, σ3, [], rfl, hst3, rfl, rfl⟩))
  have h1 : σ1.store.nodes.size = s.store.nodes.size + nl := hsz1
  rw [h1] at hrun
  rw [hsz2, h1] at hrun
  have hseq := ParamPwSeqElab.seqWith_run _ tr env _ s _ _ hrun
  simp only [List.foldl_append, foldl_decls, foldl_ltTypedSets, List.foldl_cons, List.foldl_nil,
    LTree.typedAt_cells hsh, Array.empty_append] at hseq
  simp only [List.append_assoc]
  refine ⟨_, hseq, ?_, hI3.2.1, ?_, ?_, ?_⟩
  · simp only [hsz3, hsz2, h1]
  · exact ext_trans he1 (ext_trans he2 he3)
  · rw [hsz2, h1] at hg3; exact hg3
  · exact hl3.trans (hl2.trans hl1)

/-- The function body after setup, on a declared-local body. -/
theorem elabFuncWithBody_dl (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999)
    (loc : Loc) (rc : Cell) (base : Nat) (s : State) (hI : DInv t 2 base s)
    (hrc : s.store.get rc = .valtype (dInvT t)) :
    ∃ s', ((elabFuncWithBody (configWith fr cd) [Convert.numType (.int t)] (ds ++ js ++ [i])
        loc none #[rc]).run env).run s =
      .ok (ds.map typedDeclAt ++ ltTypedSets ws js (s.store.nodes.size + nl) ++
          [e.typedAt i (s.store.nodes.size + nl + ltLeaves ws)], s') ∧
      s'.store.nodes.size = s.store.nodes.size + nl + ltLeaves ws + e.leaves ∧
      StoreInv s'.store base (dInvT t) ∧ Ext s.store s'.store := by
  let L : LabelInfo := ⟨none, some #[rc], [], false⟩
  obtain ⟨σ', hseq, hsz, hinv, hext, hgv, hlab⟩ :=
    seqWith_dl fr cd env t nl ws e ds js i hds hjs hw hsh hd
      (some (dInvT t, elabCheckedWith (configWith fr cd))) base
      { s with labels := L :: s.labels } hI
  simp only at hsz hinv hext hgv hlab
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
  simp only [hlab]
  have hret : ∀ b,
      retagLastBlock (ds.map typedDeclAt ++ ltTypedSets ws js (s.store.nodes.size + nl) ++
        [e.typedAt i (s.store.nodes.size + nl + ltLeaves ws)])
        #[e.cell (s.store.nodes.size + nl + ltLeaves ws)] b #[rc] = false := by
    intro b
    simp [retagLastBlock, divergentInferredBlock, LTree.typedAt_cells hsh]
  have hrlt : (rc : Nat) < s.store.nodes.size := lt_size_of_get s.store rc _ hrc
  have hr' : σ'.store.get rc = .valtype (dInvT t) := by
    rw [← get_prefix s.store σ'.store hI.2.1.1 rc hrlt (Nat.lt_of_lt_of_le hrlt hext.1)
      (fun i hi => (hext.2 i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hrc
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := ParamOpTreeElabEntry.checkValues_num (hooksOf (configWith fr cd)
    (elabWith (configWith fr cd)) (elabCheckedWith (configWith fr cd))) loc
    (e.cell (s.store.nodes.size + nl + ltLeaves ws)) rc env
    { σ' with locals := s.locals, labels := σ'.labels.tail } _ none none
    (ParamOpTreeElabEntry.numType_int t) hr' hgv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hext⟩

theorem elabFuncWith_dl (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999)
    (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [i]) loc none) =
        .ok (ds.map typedDeclAt ++ ltTypedSets ws js (3 + nl) ++
          [e.typedAt i (3 + nl + ltLeaves ws)], st) ∧
      st.nodes.size = 3 + nl + ltLeaves ws + e.leaves ∧ StoreInv st 3 (dInvT t) := by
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
  have h3 : S0.store.nodes.size = 3 := rfl
  have hI : DInv t 2 3 S0 := by
    refine ⟨rfl, ⟨hD, fun c d hc h => ?_, fun c w hc h => ?_⟩, le_refl 3, fun k hk => ?_⟩
    · have := lt_of_getElem?_some h; simp only [S0, Array.size_push, Array.size_empty] at this
      omega
    · have := lt_of_getElem?_some h; simp only [S0, Array.size_push, Array.size_empty] at this
      omega
    · obtain ⟨l, hl, hg, -⟩ := hS ⟨k, hk⟩
      exact ⟨l, hl, hg⟩
  obtain ⟨s', hbody, hsz, hinv, -⟩ := elabFuncWithBody_dl fr cd fenv t nl ws e ds js i hds hjs
    hw hsh hd loc 2 3 S0 hI (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  rw [h3] at hbody hsz
  rw [hbody]
  exact ⟨_, rfl, hsz, hinv⟩

/-- Lowering the `LTree` writes, then the value, from a state binding every `x_k`, `k < m`, to
itself. -/
theorem mapM_dl_tail (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) (st : Lower.LState) {m : Nat} (base : Nat)
    (hlk : ∀ k, k < m → st.locals.lookup (Convert.localName k) = some (Convert.localName k))
    (hinv : StoreInv S base (dInvT t)) (e : LTree m) (i : Instr Loc) (hsh : e.Shaped i)
    (hnh : e.NoHints i) (hd : e.depth < Lower.dispatchFuel) :
    ∀ (ws : List (Nat × LTree m)) (js : List (Instr Loc)) (c : Nat),
      List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js →
      (∀ w ∈ ws, w.1 < m ∧ w.2.depth < 99999) → base ≤ c →
      c + ltLeaves ws + e.leaves ≤ S.nodes.size →
      (((ltTypedSets ws js c ++ [e.typedAt i (c + ltLeaves ws)]).mapM
          (Lower.lowerWith lanes)).run ⟨S, info⟩).run st =
        .ok (ws.map (fun w => w.2.tcode t ++
            [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++ [e.tcode t], st)
  | [], [], c, .nil, _, hbc, hsize => by
    simp only [ltTypedSets, List.nil_append, List.map_nil, ltLeaves, List.sum_nil,
      Nat.add_zero] at hsize ⊢
    exact ParamOpTreeCode.mapM_singleton _ _ _ _ _
      (lowerAt_typedAt_codeL lanes _ st t (fun k => hlk k.val k.isLt) _ e i c hd hsh
        (typedInt_of_storeInvL _ t base e i c hsh hinv hbc hsize) hnh)
  | w :: ws, j :: js, c, .cons hwj hrest, hw, hbc, hsize => by
    obtain ⟨x, v, inf, hints, rfl, hx, hv, hhs, hvh⟩ := hwj
    rw [ltLeaves_cons] at hsize
    simp only [ltTypedSets, List.cons_append, List.map_cons]
    refine ParamPwSeqElab.mapM_cons_ok _ _ _ _ _ _ _ ?_ ?_
    · exact lowerAt_typedSetLocalL lanes _ st t (fun k => hlk k.val k.isLt) 99999 w.2 x v inf
        hints hx _ (hlk w.1 (hw w (by simp)).1) hhs c (hw w (by simp)).2 hv
        (typedInt_of_storeInvL _ t base w.2 v c hv hinv hbc
          (show c + w.2.leaves ≤ S.nodes.size by omega)) hvh
    · have h := mapM_dl_tail lanes S info t st base hlk hinv e i hsh hnh hd ws js
        (c + w.2.leaves) hrest (fun w' hw' => hw w' (by simp [hw'])) (by omega) (by omega)
      rwa [show c + w.2.leaves + ltLeaves ws = c + (w.2.leaves + ltLeaves ws) by omega] at h

/-- **Lowering the typed declared-local body with `LTree` writes and value** from the
function-entry state. -/
theorem mapM_dl_code (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth < 99999) (hsh : e.Shaped i) (hnh : e.NoHints i)
    (hd : e.depth < Lower.dispatchFuel)
    (hinv : StoreInv S 3 (dInvT t)) (hsize : 3 + nl + ltLeaves ws + e.leaves ≤ S.nodes.size) :
    (((ds.map typedDeclAt ++ ltTypedSets ws js (3 + nl) ++
        [e.typedAt i (3 + nl + ltLeaves ws)]).mapM (Lower.lowerWith lanes)).run ⟨S, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ds.map (fun _ => []) ++ (ws.map (fun w => w.2.tcode t ++
            [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++ [e.tcode t]),
        declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t) (dDeclIdx nl)) := by
  obtain ⟨hd1, -, hlk⟩ := mapM_dDecls_entry lanes ⟨S, info⟩ t nl ds hds
  rw [List.append_assoc]
  exact mapM_append_ok _ _ _ _ _ _ _ _ _ hd1
    (mapM_dl_tail lanes S info t _ 3 hlk hinv e i hsh hnh hd ws js (3 + nl) hjs hw (by omega)
      hsize)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody
