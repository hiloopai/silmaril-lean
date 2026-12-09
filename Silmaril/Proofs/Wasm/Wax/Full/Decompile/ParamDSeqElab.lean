module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedInt.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: the declared-local body through `seqWith`, `elabFuncWith` and lowering

See `Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Thms` for the statements.

* The generic `Step`/`Run` loop lemma of `PwSeqElab` (`seqWith_run`), with `run_append`.
* `step_decl`, `step_set` and `step_read`: each statement kind is a `Step` that keeps `DInv`,
  extends the store (`Ext`) and keeps `labels`. `run_decls` and `run_sets` chain them.
* `elabFuncWithBody_d` and `elabFuncWith_d` follow the parameter-write wrappers. The end check
  reads the read's fresh cell.
* `mapM_d_code`: #9313's `mapM_dDecls_entry`, then `mapM_d_tail` (`lowerAt_typedSetLocal` and
  `lowerAt_typedGetLocal`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab (Step Run)

theorem run_append {recur : Instr Loc → ElabM TypedInstr} {env : ModuleEnv} :
    ∀ (a b : List (Instr Loc)) (σ : State) (oa : List TypedInstr) (σ1 : State)
      (ob : List TypedInstr) (σ2 : State),
      Run recur env a σ oa σ1 → Run recur env b σ1 ob σ2 →
      Run recur env (a ++ b) σ (oa ++ ob) σ2
  | [], b, σ, oa, σ1, ob, σ2, ⟨ho, hσ⟩, hb => by subst ho hσ; simpa using hb
  | j :: a, b, σ, oa, σ1, ob, σ2, ⟨j', σm, oa', ho, hs, ha⟩, hb => by
    subst ho
    exact ⟨j', σm, oa' ++ ob, rfl, hs, run_append a b σm oa' σ1 ob σ2 ha hb⟩

theorem make_get_new (s : Store) (v : InferredType) : (s.make v).2.get (s.make v).1 = v := by
  simp [Store.make, Store.get, Store.find, Store.find.go]

theorem make_agree (s : Store) (v : InferredType) :
    ∀ i, i < s.nodes.size → (s.make v).2.nodes[i]? = s.nodes[i]? := by
  intro i hi
  simp [Store.make, Array.getElem?_push, Nat.ne_of_lt hi]

theorem make_size (s : Store) (v : InferredType) :
    (s.make v).2.nodes.size = s.nodes.size + 1 := by simp [Store.make]

theorem ext_refl (S : Store) : Ext S S := ⟨le_refl _, fun _ _ => rfl⟩

theorem ext_trans {S1 S2 S3 : Store} (h1 : Ext S1 S2) (h2 : Ext S2 S3) : Ext S1 S3 :=
  ⟨le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (by have := h1.1; omega), h1.2 i hi]⟩

theorem localsTyped_of {t : Silmaril.Wasm.IntType} {m base : Nat} {σ : State}
    (h : DInv t m base σ) (hm : 2 ≤ m) : LocalsTyped σ (dInvT t) := fun k =>
  let ⟨l, hl, hg⟩ := h.2.2.2 k.val (by omega)
  ⟨l, hl, hg, by rw [h.1]; simp⟩

/-- `DInv` survives a store that extends the old one, with the same bindings and `uninit`. -/
theorem dInv_extend {t : Silmaril.Wasm.IntType} {m base : Nat} {σ σ' : State}
    (h : DInv t m base σ) (hu : σ'.uninit = []) (hl : σ'.locals = σ.locals)
    (hinv : StoreInv σ'.store σ.store.nodes.size (dInvT t))
    (hsz : σ.store.nodes.size ≤ σ'.store.nodes.size)
    (hag : ∀ i, i < σ.store.nodes.size → σ'.store.nodes[i]? = σ.store.nodes[i]?) :
    DInv t m base σ' := by
  obtain ⟨-, hinv0, hb, hloc⟩ := h
  refine ⟨hu, inv_widen σ.store σ'.store base _ _ hb hinv0 hinv hag, by omega, ?_⟩
  intro k hk
  obtain ⟨l, hlk, hg⟩ := hloc k hk
  refine ⟨l, by rw [hl]; exact hlk, ?_⟩
  have hlt : (l.cell : Nat) < σ.store.nodes.size := lt_size_of_get σ.store l.cell _ hg
  rw [← get_prefix σ.store σ'.store hinv0.1 l.cell hlt (Nat.lt_of_lt_of_le hlt hsz)
    (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hlt)).symm)]
  exact hg

/-- A declaration is a `Step`, and extends `DInv` by one local. -/
theorem step_decl (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {m : Nat}
    {j : Instr Loc} (hsh : DeclShaped t m j) (base : Nat) (σ : State) (hI : DInv t m base σ) :
    ∃ σ', Step (elabWith cfg) env j σ (typedDeclAt j) σ' ∧ DInv t (m + 1) base σ' ∧
      σ'.store.nodes.size = σ.store.nodes.size + 1 ∧ Ext σ.store σ'.store ∧
      σ'.labels = σ.labels := by
  obtain ⟨x, hx, hrun⟩ := elabAt_declShaped cfg env t hsh 99999
    { σ with reachable := true, holes := [], blockArgs := #[] }
  obtain ⟨hu, hinv0, hb, hloc⟩ := hI
  have hmk := inv_make σ.store (dInvT t) hinv0.1
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, ⟨hu, ?_, ?_, ?_⟩, make_size _ _,
    ⟨by simp [make_size], make_agree σ.store _⟩, rfl⟩
  · obtain ⟨y, info, hints, rfl, -, -⟩ := hsh
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  all_goals try (obtain ⟨y, info, hints, rfl, -, -⟩ := hsh; first | (intro; rfl) | rfl)
  · exact inv_widen σ.store _ base σ.store.nodes.size _ hb hinv0 hmk (make_agree σ.store _)
  · simp only [make_size]; omega
  · intro k hk
    by_cases hkm : k = m
    · subst hkm
      refine ⟨⟨(σ.store.make (.valtype (dInvT t))).1, x.loc⟩, by simp, ?_⟩
      exact make_get_new σ.store _
    · obtain ⟨l, hlk, hg⟩ := hloc k (by omega)
      have hne : Convert.localName k ≠ Convert.localName m := fun he =>
        hkm (Param.DResolveP.localName_inj he)
      refine ⟨l, by simp [List.lookup_cons, beq_false_of_ne hne, hlk], ?_⟩
      have hlt : (l.cell : Nat) < σ.store.nodes.size := lt_size_of_get σ.store l.cell _ hg
      rw [← get_prefix σ.store (σ.store.make (.valtype (dInvT t))).2 hinv0.1 l.cell hlt
        (by rw [make_size]; exact Nat.lt_succ_of_lt hlt)
        (fun i hi => (make_agree σ.store _ i (Nat.lt_of_le_of_lt hi hlt)).symm)]
      exact hg

/-- **The declarations** `x_m, …, x_{m+len-1}`, as a `Run`. -/
theorem run_decls (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) (base : Nat) :
    ∀ (len m : Nat) (ds : List (Instr Loc)) (σ : State),
      List.Forall₂ (DeclShaped t) (List.range' m len) ds → DInv t m base σ →
      ∃ σ', Run (elabWith cfg) env ds σ (ds.map typedDeclAt) σ' ∧
        DInv t (m + len) base σ' ∧
        σ'.store.nodes.size = σ.store.nodes.size + len ∧ Ext σ.store σ'.store ∧
        σ'.labels = σ.labels
  | 0, m, ds, σ, h, hI => by
    cases h
    exact ⟨σ, ⟨rfl, rfl⟩, hI, rfl, ext_refl _, rfl⟩
  | len + 1, m, d :: ds, σ, .cons hd hrest, hI => by
    obtain ⟨σ1, hst, hI1, hsz1, he1, hl1⟩ := step_decl cfg env t hd base σ hI
    obtain ⟨σ2, hrun, hI2, hsz2, he2, hl2⟩ :=
      run_decls cfg env t base len (m + 1) ds σ1 hrest hI1
    refine ⟨σ2, ⟨_, σ1, _, rfl, hst, hrun⟩, ?_, by omega, ext_trans he1 he2,
      hl2.trans hl1⟩
    rw [show m + (len + 1) = m + 1 + len by omega]
    exact hI2

theorem dLeaves_cons (w : Nat × OpTree) (ws : List (Nat × OpTree)) :
    dLeaves (w :: ws) = w.2.leaves + dLeaves ws := by simp [dLeaves]

/-- A write to a visible local is a `Step`, and keeps `DInv`. -/
theorem step_set (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {m base k : Nat} (hm : 2 ≤ m) (hk : k < m) {e : OpTree}
    {j : Instr Loc} (hsh : e.SetLocal k j) (hd : e.depth ≤ 99997) (σ : State)
    (hI : DInv t m base σ) :
    ∃ σ', Step (elabWith (configWith fr cd)) env j σ
        (e.typedSetAt j σ.store.nodes.size) σ' ∧
      DInv t m base σ' ∧ σ'.store.nodes.size = σ.store.nodes.size + e.leaves ∧
      Ext σ.store σ'.store ∧ σ'.labels = σ.labels := by
  obtain ⟨l, hl, hlt⟩ := hI.2.2.2 k hk
  have hs := localsTyped_of hI hm
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_setLocal fr cd env t hsh 99997 hd
    { σ with reachable := true, holes := [], blockArgs := #[] } hs hI.2.1.1 l hl hlt
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, ?_, hsz,
    ⟨by rw [hsz]; exact Nat.le_add_right _ _, hag⟩, rfl⟩
  · obtain ⟨x, v, info, hints, rfl, -, hv, -, -⟩ := hsh
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children,
      ParamOpTreeElabEntry.holeEvents_shaped hv]
  all_goals try (obtain ⟨x, v, info, hints, rfl, -, -, -, -⟩ := hsh; first | (intro; rfl) | rfl)
  · exact dInv_extend hI (by simp [hI.1]) rfl hinv (by rw [hsz]; exact Nat.le_add_right _ _) hag

/-- **The writes**, each to a visible local, as a `Run`. -/
theorem run_sets (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {m base : Nat} (hm : 2 ≤ m) :
    ∀ (ws : List (Nat × OpTree)) (js : List (Instr Loc)) (σ : State),
      List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js →
      (∀ w ∈ ws, w.1 < m ∧ w.2.depth ≤ 99997) → DInv t m base σ →
      ∃ σ', Run (elabWith (configWith fr cd)) env js σ
          (dTypedSets ws js σ.store.nodes.size) σ' ∧ DInv t m base σ' ∧
        σ'.store.nodes.size = σ.store.nodes.size + dLeaves ws ∧ Ext σ.store σ'.store ∧
        σ'.labels = σ.labels
  | [], [], σ, .nil, _, hI => ⟨σ, ⟨rfl, rfl⟩, hI, by simp [dLeaves], ext_refl _, rfl⟩
  | w :: ws, j :: js, σ, .cons hwj hrest, hw, hI => by
    obtain ⟨σ1, hst, hI1, hsz1, he1, hl1⟩ :=
      step_set fr cd env t hm (hw w (by simp)).1 hwj (hw w (by simp)).2 σ hI
    obtain ⟨σ2, hrun, hI2, hsz2, he2, hl2⟩ := run_sets fr cd env t hm ws js σ1 hrest
      (fun w' hw' => hw w' (by simp [hw'])) hI1
    refine ⟨σ2, ⟨_, σ1, _, rfl, hst, ?_⟩, hI2, by rw [hsz2, hsz1, dLeaves_cons]; omega,
      ext_trans he1 he2, hl2.trans hl1⟩
    rw [hsz1] at hrun
    exact hrun

/-- The read of a visible local is a `Step`; its cell holds `dInvT t`. -/
theorem step_read (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {m base r : Nat}
    (hr : r < m) {j : Instr Loc} (hsh : GetLocal r j) (σ : State) (hI : DInv t m base σ) :
    ∃ σ', Step (elabWith cfg) env j σ (typedGetAt j σ.store.nodes.size) σ' ∧
      DInv t m base σ' ∧ σ'.store.nodes.size = σ.store.nodes.size + 1 ∧
      σ'.store.get σ.store.nodes.size = .valtype (dInvT t) ∧ Ext σ.store σ'.store ∧
      σ'.labels = σ.labels := by
  obtain ⟨l, hl, hlt⟩ := hI.2.2.2 r hr
  have hrun := elabAt_getLocal cfg env t hsh 99999
    { σ with reachable := true, holes := [], blockArgs := #[] } l hl hlt (by simp [hI.1])
  have hmk := inv_make σ.store (dInvT t) hI.2.1.1
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, ?_, make_size _ _, make_get_new _ _,
    ⟨by simp [make_size], make_agree σ.store _⟩, rfl⟩
  · obtain ⟨x, info, hints, rfl, -, -⟩ := hsh
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  all_goals try (obtain ⟨x, info, hints, rfl, -, -⟩ := hsh; first | (intro; rfl) | rfl)
  · exact dInv_extend hI hI.1 rfl hmk (by simp [make_size]) (make_agree σ.store _)

theorem foldl_decls (ds : List (Instr Loc)) (st : Array Cell) :
    (ds.map typedDeclAt).foldl (fun st j' => st ++ j'.info.cells) st = st := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : (typedDeclAt d).info.cells = #[] := by unfold typedDeclAt; split <;> rfl
    rw [this, Array.append_empty, ih]

theorem foldl_dTypedSets (ws : List (Nat × OpTree)) (js : List (Instr Loc)) (c : Nat)
    (st : Array Cell) :
    (dTypedSets ws js c).foldl (fun st j' => st ++ j'.info.cells) st = st := by
  induction ws generalizing js c st with
  | nil => simp [dTypedSets]
  | cons w ws ih =>
    cases js with
    | nil => simp [dTypedSets]
    | cons j js =>
      simp only [dTypedSets, List.foldl_cons]
      have : (w.2.typedSetAt j c).info.cells = #[] := by
        unfold OpTree.typedSetAt; split <;> rfl
      rw [this, Array.append_empty, ih]

theorem typedGetAt_cells {r : Nat} {j : Instr Loc} (h : GetLocal r j) (c : Nat) :
    (typedGetAt j c).info.cells = #[c] := by
  obtain ⟨x, info, hints, rfl, -, -⟩ := h; rfl

theorem dDeclIdx_eq (nl : Nat) : dDeclIdx nl = List.range' 2 nl := by
  simp [dDeclIdx, List.range'_eq_map_range]

/-- **`seqWith` on a declared-local body**: the declarations, the writes, then the read. -/
theorem seqWith_d (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × OpTree)) (r : Nat)
    (ds js : List (Instr Loc)) (jr : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hr : r < 2 + nl)
    (hjr : GetLocal r jr)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (base : Nat)
    (s : State) (hI : DInv t 2 base s) :
    ∃ σ', ((seqWith (elabWith (configWith fr cd)) (ds ++ js ++ [jr]) tr).run env).run s =
        .ok ((ds.map typedDeclAt ++ dTypedSets ws js (s.store.nodes.size + nl) ++
            [typedGetAt jr (s.store.nodes.size + nl + dLeaves ws)],
          #[s.store.nodes.size + nl + dLeaves ws], true), σ') ∧
      σ'.store.nodes.size = s.store.nodes.size + nl + dLeaves ws + 1 ∧
      StoreInv σ'.store base (dInvT t) ∧ Ext s.store σ'.store ∧
      σ'.store.get (s.store.nodes.size + nl + dLeaves ws) = .valtype (dInvT t) ∧
      σ'.labels = s.labels := by
  rw [dDeclIdx_eq] at hds
  obtain ⟨σ1, hr1, hI1, hsz1, he1, hl1⟩ :=
    run_decls (configWith fr cd) env t base nl 2 ds { s with reachable := true } hds hI
  obtain ⟨σ2, hr2, hI2, hsz2, he2, hl2⟩ := run_sets fr cd env t (by omega) ws js σ1 hjs
    (fun w hw' => by have := hw w hw'; omega) hI1
  obtain ⟨σ3, hst3, hI3, hsz3, hg3, he3, hl3⟩ :=
    step_read (configWith fr cd) env t (by omega) hjr σ2 hI2
  have hrun := run_append _ _ _ _ _ _ _ hr1 (run_append _ _ _ _ _ _ _ hr2
    (show Run (elabWith (configWith fr cd)) env [jr] σ2 [typedGetAt jr σ2.store.nodes.size] σ3
      from ⟨_, σ3, [], rfl, hst3, rfl, rfl⟩))
  have h1 : σ1.store.nodes.size = s.store.nodes.size + nl := hsz1
  rw [h1] at hrun
  rw [hsz2, h1] at hrun
  have hseq := ParamPwSeqElab.seqWith_run _ tr env _ s _ _ hrun
  simp only [List.foldl_append, foldl_decls, foldl_dTypedSets, List.foldl_cons, List.foldl_nil,
    typedGetAt_cells hjr, Array.empty_append] at hseq
  simp only [List.append_assoc]
  refine ⟨_, hseq, ?_, hI3.2.1, ?_, ?_, ?_⟩
  · simp only [hsz3, hsz2, h1]
  · exact ext_trans he1 (ext_trans he2 he3)
  · rw [hsz2, h1] at hg3; exact hg3
  · exact hl3.trans (hl2.trans hl1)

/-- The function body after setup, on a declared-local body. -/
theorem elabFuncWithBody_d (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × OpTree)) (r : Nat)
    (ds js : List (Instr Loc)) (jr : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hr : r < 2 + nl)
    (hjr : GetLocal r jr)
    (loc : Loc) (rc : Cell) (base : Nat) (s : State) (hI : DInv t 2 base s)
    (hrc : s.store.get rc = .valtype (dInvT t)) :
    ∃ s', ((elabFuncWithBody (configWith fr cd) [Convert.numType (.int t)] (ds ++ js ++ [jr])
        loc none #[rc]).run env).run s =
      .ok (ds.map typedDeclAt ++ dTypedSets ws js (s.store.nodes.size + nl) ++
          [typedGetAt jr (s.store.nodes.size + nl + dLeaves ws)], s') ∧
      s'.store.nodes.size = s.store.nodes.size + nl + dLeaves ws + 1 ∧
      StoreInv s'.store base (dInvT t) ∧ Ext s.store s'.store := by
  let L : LabelInfo := ⟨none, some #[rc], [], false⟩
  obtain ⟨σ', hseq, hsz, hinv, hext, hgv, hlab⟩ :=
    seqWith_d fr cd env t nl ws r ds js jr hds hjs hw hr hjr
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
      retagLastBlock (ds.map typedDeclAt ++ dTypedSets ws js (s.store.nodes.size + nl) ++
        [typedGetAt jr (s.store.nodes.size + nl + dLeaves ws)])
        #[s.store.nodes.size + nl + dLeaves ws] b #[rc] = false := by
    intro b
    simp [retagLastBlock, divergentInferredBlock, typedGetAt_cells hjr]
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
    (s.store.nodes.size + nl + dLeaves ws) rc env
    { σ' with locals := s.locals, labels := σ'.labels.tail } _ none none
    (ParamOpTreeElabEntry.numType_int t) hr' hgv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hext⟩

theorem elabFuncWith_d (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × OpTree)) (r : Nat)
    (ds js : List (Instr Loc)) (jr : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hr : r < 2 + nl)
    (hjr : GetLocal r jr)
    (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [jr]) loc none) =
        .ok (ds.map typedDeclAt ++ dTypedSets ws js (3 + nl) ++
          [typedGetAt jr (3 + nl + dLeaves ws)], st) ∧
      st.nodes.size = 3 + nl + dLeaves ws + 1 ∧ StoreInv st 3 (dInvT t) := by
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
  obtain ⟨s', hbody, hsz, hinv, -⟩ := elabFuncWithBody_d fr cd fenv t nl ws r ds js jr hds hjs
    hw hr hjr loc 2 3 S0 hI (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  rw [h3] at hbody hsz
  rw [hbody]
  exact ⟨_, rfl, hsz, hinv⟩

/-- Lowering the writes, then the read, from a state binding every `x_k`, `k < m`, to itself. -/
theorem mapM_d_tail (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) (st : Lower.LState) (m base : Nat) (hm : 2 ≤ m)
    (hlk : ∀ k, k < m → st.locals.lookup (Convert.localName k) = some (Convert.localName k))
    (hinv : StoreInv S base (dInvT t)) (r : Nat) (hr : r < m) (jr : Instr Loc)
    (hjr : GetLocal r jr) (cr : Nat) :
    ∀ (ws : List (Nat × OpTree)) (js : List (Instr Loc)) (c : Nat),
      List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js →
      (∀ w ∈ ws, w.1 < m ∧ w.2.depth < 99999) → base ≤ c →
      c + dLeaves ws ≤ S.nodes.size →
      (((dTypedSets ws js c ++ [typedGetAt jr cr]).mapM (Lower.lowerWith lanes)).run
          ⟨S, info⟩).run st =
        .ok (ws.map (fun w => w.2.tcode t ++
            [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++
          [[.localGet (.id (Convert.localName r))]], st)
  | [], [], c, .nil, _, _, _ => by
    obtain ⟨x, inf, hints, rfl, hx, hhs⟩ := hjr
    simp only [dTypedSets, List.nil_append, List.map_nil]
    exact ParamOpTreeCode.mapM_singleton _ _ _ _ _
      (lowerAt_typedGetLocal lanes _ st 99999 x inf hints hx _ (hlk r hr) hhs cr)
  | w :: ws, j :: js, c, .cons hwj hrest, hw, hbc, hsize => by
    obtain ⟨x, v, inf, hints, rfl, hx, hv, hhs, hvh⟩ := hwj
    rw [dLeaves_cons] at hsize
    simp only [dTypedSets, List.cons_append, List.map_cons]
    have hloc : ∀ k : Fin 2,
        st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val) :=
      fun k => hlk k.val (by omega)
    refine ParamPwSeqElab.mapM_cons_ok _ _ _ _ _ _ _ ?_ ?_
    · exact lowerAt_typedSetLocal lanes _ st t hloc 99999 w.2 x v inf hints hx _
        (hlk w.1 (hw w (by simp)).1) hhs c (hw w (by simp)).2 hv
        (typedInt_of_storeInv _ t base w.2 v c hv hinv hbc
          (show c + w.2.leaves ≤ S.nodes.size by omega)) hvh
    · exact mapM_d_tail lanes S info t st m base hm hlk hinv r hr jr hjr cr ws js
        (c + w.2.leaves) hrest (fun w' hw' => hw w' (by simp [hw'])) (by omega) (by omega)

theorem mapM_append_ok (f : TypedInstr → Lower.LowerM (List Target.TInstr))
    (xs ys : List TypedInstr) (T : Typing) (st st1 st2 : Lower.LState)
    (rs1 rs2 : List (List Target.TInstr))
    (h1 : ((xs.mapM f).run T).run st = .ok (rs1, st1))
    (h2 : ((ys.mapM f).run T).run st1 = .ok (rs2, st2)) :
    (((xs ++ ys).mapM f).run T).run st = .ok (rs1 ++ rs2, st2) := by
  simp only [ReaderT.run, StateT.run] at h1 h2
  simp [List.mapM_append, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h1, h2]

/-- **Lowering the typed declared-local body** from the function-entry state: no code for the
declarations, each write's code and `local.set $x_k`, then `local.get $x_r`. The final state is
`declsFrom`, whose allocated locals are the declared ones. -/
theorem mapM_d_code (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × OpTree)) (r : Nat)
    (ds js : List (Instr Loc)) (jr : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth < 99999) (hr : r < 2 + nl) (hjr : GetLocal r jr)
    (hinv : StoreInv S 3 (dInvT t)) (hsize : 3 + nl + dLeaves ws ≤ S.nodes.size) :
    (((ds.map typedDeclAt ++ dTypedSets ws js (3 + nl) ++
        [typedGetAt jr (3 + nl + dLeaves ws)]).mapM (Lower.lowerWith lanes)).run ⟨S, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ds.map (fun _ => []) ++ (ws.map (fun w => w.2.tcode t ++
            [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++
          [[.localGet (.id (Convert.localName r))]]),
        declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t) (dDeclIdx nl)) := by
  obtain ⟨hd1, -, hlk⟩ := mapM_dDecls_entry lanes ⟨S, info⟩ t nl ds hds
  rw [List.append_assoc]
  exact mapM_append_ok _ _ _ _ _ _ _ _ _ hd1
    (mapM_d_tail lanes S info t _ (2 + nl) 3 (by omega) hlk hinv r hr jr hjr _ ws js (3 + nl)
      hjs hw (by omega) hsize)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab
