module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Function.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Body.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarSequence
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarTyping
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarChecked
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarBody

/-! # Proofs: scalar functions

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Function.Thms` for the statements.

* `holeEvents_scalar`, `countHoles_scalar`: by `holeEvents_eq`, a scalar statement has no holes.
  So `seqWith`'s hole and block-parameter paths are not taken.
* `elabChecked_scalar_settled`: in check position, the production check modes return `none`
  without changing the state (`forIn_const`). The statement is then synthesized (`elab_scalar`)
  and checked (`checkWith_numeric`).
* `seqAt_scalar_settled`: `seqWith` unfolded. Its loop keeps `SeqInv` along the body
  (`forIn_zipIdx_inv`): the trees so far are `Settled` in order, and the stack is their cells.
* `checkValues_settled`, `mapM_rets`, `withLabel_full`, `funcBody_scalar`, `elabFunc_scalar`:
  the function's result cells, label, final value check and scope.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs.Function

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Fragment.Proofs.Seq

/-- Scalar expressions contain no hole events. -/
theorem holeEvents_scalar (l : Loc) {Γ : ScalarLocals} : ∀ (e : Wax.Instr) {c k},
    scalarCode Γ e = some (c, k) → ∀ ev ∈ holeEvents (embedInstr l e), ev.1 = false := by
  intro e
  induction e using Wax.Instr.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True) (motive_6 := fun _ => True) with
  | get x =>
    intro c k _ ev hev
    rw [holeEvents_eq] at hev
    simp only [embedInstr, node, Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.flatMap_nil,
      List.nil_append, List.append_nil, List.mem_singleton] at hev
    simp [hev]
  | binop o a b iha ihb =>
    intro c k he ev hev
    simp only [scalarCode] at he
    rcases ha : scalarCode Γ a with _ | ⟨ca, ka⟩ <;> simp only [ha] at he
    · cases he
    rcases hb : scalarCode Γ b with _ | ⟨cb, kb⟩ <;> simp only [hb, Option.bind] at he
    · simp at he
    rw [holeEvents_eq] at hev
    simp only [embedInstr, node, Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.flatMap_cons,
      List.flatMap_nil, List.nil_append,
      List.append_nil, List.mem_append, List.mem_singleton] at hev
    rcases hev with (hev | hev) | hev
    · exact iha ha ev hev
    · exact ihb hb ev hev
    · simp [hev]
  | unop op a iha =>
    intro c k he ev hev
    rcases ha : scalarCode Γ a with _ | ⟨ca, ka⟩
    · cases op <;> simp [scalarCode, ha] at he
    rw [holeEvents_eq] at hev
    simp only [embedInstr, node, Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.flatMap_cons,
      List.flatMap_nil, List.nil_append,
      List.append_nil, List.mem_append, List.mem_singleton] at hev
    rcases hev with hev | hev
    · exact iha ha ev hev
    · simp [hev]
  | _ => first | trivial | (intro c k he; simp [scalarCode] at he)

theorem countHoles_scalar (l : Loc) {Γ : ScalarLocals} {e : Wax.Instr} {c k}
    (he : scalarCode Γ e = some (c, k)) : countHoles (embedInstr l e) = 0 := by
  unfold countHoles
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro ev hev
  simp [holeEvents_scalar l e he ev hev]


open Silmaril.Wasm.Wax.Full.Fragment.Proofs.Checked in
theorem checked_lanes_none (fr : List (String × String × Bool)) (cd : Bool) (t : IValType) (l : Loc)
    {Γ : ScalarLocals} {e : Wax.Instr} {c k} (he : scalarCode Γ e = some (c, k)) :
    ∀ ck ∈ (configWith fr cd).checked, ∀ hooks env σ,
      ck hooks t (embedInstr l e) env σ = .ok (none, σ) := by
  intro ck hck hooks env σ
  simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hck
  rcases hck with rfl | rfl | rfl
  · rw [control_checked_none hooks t l he]; rfl
  · simp only [GC.checkedMode, GC.checkedWith, bind, ReaderT.bind, StateT.bind, Except.bind]
    have hr : (readThe ModuleEnv : ElabM ModuleEnv) env σ = .ok (env, σ) := rfl
    simp only [read, MonadReader.read, ReaderT.read] at *
    rw [hr]
    simp only
    rw [Fragment.gc_elabChecked_none _ hooks.elabInstr t l he]; rfl
  · rw [handlers_checked_none hooks t l he]; rfl

theorem forIn_const {γ β : Type} (L : List γ) (f : γ → β → ElabM (ForInStep β)) (b : β)
    (env : ModuleEnv) (hf : ∀ x ∈ L, ∀ σ, f x b env σ = .ok (.yield b, σ)) :
    ∀ σ, forIn L b f env σ = .ok (b, σ) := by
  induction L with
  | nil => intro σ; rfl
  | cons x L ih =>
    intro σ
    simp only [List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [hf x (by simp) σ]
    exact ih (fun y h => hf y (by simp [h])) σ


open Silmaril.Wasm.Wax.Full.Fragment.Proofs.Checked in
theorem elabChecked_scalar_settled (fr : List (String × String × Bool)) (cd : Bool)
    (Γ : ScalarLocals) (l : Loc) {e : Wax.Instr} {c : List Silmaril.Wasm.Instr} {k : Scalar}
    (he : scalarCode Γ e = some (c, k)) {n : Nat} (hn : scalarDepth e < n) (t : IValType)
    (env : ModuleEnv) {σ σ' : State} {r : TypedInstr} (hP : EnvOk Γ σ)
    (h : elabCheckedAt (configWith fr cd) (n + 1) t (embedInstr l e) env σ = .ok (r, σ')) :
    ∃ S', σ' = { σ with store := S' } ∧ Settled S' Γ e r ∧ Frame σ.store S' := by
  simp only [elabCheckedAt, elabCheckedDescWith, bind, ReaderT.bind, StateT.bind,
    Except.bind] at h
  rw [forIn_const (configWith fr cd).checked _ (none, ()) env ?hf σ] at h
  case hf =>
    intro ck hck σ0
    simp only [ReaderT.bind, bind, StateT.bind, Except.bind]
    rw [checked_lanes_none fr cd t l he ck hck _ env σ0]
    rfl
  simp only at h
  obtain ⟨τ, S', hrun, hset, hF⟩ := Proofs.elab_scalar (configWith fr cd) env Γ l n e c k he hn σ hP
  obtain ⟨i', σ1, h1, h⟩ := bind_ok (x := elabAt (configWith fr cd) n (embedInstr l e)) h
  rw [hrun] at h1; cases h1
  obtain ⟨cell, hcells, hcell⟩ := settled_nodeOk hset c k he
  obtain ⟨u, σ2, h2, h⟩ := bind_ok (x := one τ) h
  have hone : one τ env { σ with store := S' } = .ok (cell, { σ with store := S' }) := by
    simp only [one, hcells]; rfl
  rw [hone] at h2; cases h2
  obtain ⟨w, σ3, h3, h⟩ := bind_ok h
  have := Fragment.checkWith_numeric _ _ t env (σ := { σ with store := S' }) hcell h3
  subst this
  cases h
  exact ⟨S', rfl, hset, hF⟩

theorem forIn_zipIdx_inv {β : Type} (I : List Wax.Instr → β → State → Prop)
    (R : Instr Loc → Wax.Instr → Prop) (f : Instr Loc × Nat → β → ElabM (ForInStep β))
    (env : ModuleEnv)
    (hstep : ∀ j e k esDone acc σ r σ', R j e → I esDone acc σ → f (j, k) acc env σ = .ok (r, σ') →
      ∃ acc', r = .yield acc' ∧ I (esDone ++ [e]) acc' σ') :
    ∀ {rest : List (Instr Loc)} {esRest : List Wax.Instr}, List.Forall₂ R rest esRest →
      ∀ n esDone acc σ r σ', I esDone acc σ → forIn (rest.zipIdx n) acc f env σ = .ok (r, σ') →
        I (esDone ++ esRest) r σ' := by
  intro rest esRest hR
  induction hR with
  | nil => intro n esDone acc σ r σ' hI h; cases h; simpa using hI
  | @cons j e rest esRest hje _ ih =>
    intro n esDone acc σ r σ' hI h
    simp only [List.zipIdx_cons, List.forIn_cons] at h
    obtain ⟨st, σ1, h1, h⟩ := bind_ok h
    obtain ⟨acc', rfl, hI'⟩ := hstep j e n esDone acc σ st σ1 hje hI h1
    have := ih (n + 1) _ acc' σ1 r σ' hI' h
    simpa using this

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List α} {l₄ : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₃ l₄ → List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h₁ h₂, h => .cons h₁ (forall₂_append h₂ h)

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {b}, b ∈ l₂ → ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hr, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr'⟩ := forall₂_mem_right hr h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr'⟩

/-- A settled scalar tree is not a block, `loop` or `if`, so the function end never retags
it (`divergentInferredBlock`). -/
theorem settled_not_divergent {S : Store} {Γ : ScalarLocals} {e : Wax.Instr} {τ : TypedInstr}
    (h : Settled S Γ e τ) : divergentInferredBlock τ = false := by
  unfold divergentInferredBlock
  cases e with
  | get x => obtain ⟨-, ⟨l, hd⟩, -⟩ := h; rw [hd]; simp
  | binop o a b => obtain ⟨-, ⟨l, τa, τb, hd, -⟩, -⟩ := h; rw [hd]; simp
  | unop op a => obtain ⟨-, ⟨l, τa, hd, -⟩, -⟩ := h; rw [hd]; simp
  | _ => simp [Settled] at h

/-- With no divergent inferred block in the body, the function end keeps the body. -/
theorem retagLastBlock_false {body : List TypedInstr} {stack : Array Cell} {lc : Bool}
    {rets : Array Cell} (h : ∀ τ ∈ body, divergentInferredBlock τ = false) :
    retagLastBlock body stack lc rets = false := by
  unfold retagLastBlock
  cases hrev : body.reverse with
  | nil => rfl
  | cons last rest =>
    have hl : last ∈ body := List.mem_reverse.1 (hrev ▸ List.mem_cons_self)
    simp [h last hl]

/-- The loop invariant: trees `Settled` position by position, the stack their cells, and no
stack-polymorphic statement so far (`seqWith`'s `poly` flag). -/
def SeqInv (Γ : ScalarLocals) (S0 : Store) (esDone : List Wax.Instr)
    (acc : Array TypedInstr × Array Cell × Bool) (σ : State) : Prop :=
  EnvOk Γ σ ∧ Frame S0 σ.store ∧ σ.reachable = true ∧
    List.Forall₂ (fun e τ => Settled σ.store Γ e τ) esDone acc.1.toList ∧
    acc.2.1.toList = acc.1.toList.flatMap (·.info.cells.toList) ∧ acc.2.2 = false

theorem seqAt_scalar_settled (fr : List (String × String × Bool)) (cd : Bool) (Γ : ScalarLocals)
    {body : List (Instr Loc)} {es : List Wax.Instr} (hR : List.Forall₂ (StmtOf Γ) body es)
    (single : Option IValType) (env : ModuleEnv) {σ σ' : State}
    {res : List TypedInstr × Array Cell × Bool} (hP : EnvOk Γ σ)
    (h : (mkHooks (configWith fr cd)).elabSeqAt single body env σ = .ok (res, σ')) :
    List.Forall₂ (fun e τ => Settled σ'.store Γ e τ) es res.1 ∧
      res.2.1.toList = res.1.flatMap (·.info.cells.toList) ∧ res.2.2 = true ∧
      Frame σ.store σ'.store := by
  simp only [mkHooks, hooksOf] at h
  unfold seqWith at h
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure] at h
  split at h
  · cases h
  next v hv =>
  have key := forIn_zipIdx_inv (SeqInv Γ σ.store) (StmtOf Γ) _ env ?hstep hR 0 [] (#[], #[], false) _ _ _
    ?hI0 hv
  case hI0 =>
    exact ⟨hP, Proofs.UF.frame_refl _, rfl, List.Forall₂.nil, rfl, rfl⟩
  case hstep =>
    intro j e k esDone acc σ0 r σ1 hR hI hf
    obtain ⟨l, c, k', rfl, he, hn⟩ := hR
    have hc : countHoles (embedInstr l e) = 0 := countHoles_scalar l he
    have hb : statementArgs acc.2.1.size (embedInstr l e).desc = 0 := by
      rcases Proofs.Checked.scalar_shape he with ⟨x, rfl⟩ | ⟨o, a, b, rfl⟩ | ⟨o, a, rfl⟩ <;> rfl
    -- A scalar statement is neither stack-polymorphic nor inline, so it pushes its values.
    have hpoly : stackPolymorphic (embedInstr l e).desc = false := by
      rcases Proofs.Checked.scalar_shape he with ⟨x, rfl⟩ | ⟨o, a, b, rfl⟩ | ⟨o, a, rfl⟩ <;> rfl
    have hinl : inlineStatement (embedInstr l e).desc = false := by
      rcases Proofs.Checked.scalar_shape he with ⟨x, rfl⟩ | ⟨o, a, b, rfl⟩ | ⟨o, a, rfl⟩ <;> rfl
    unfold seqWithStep at hf
    simp only [hc, hb, gt_iff_lt, Nat.lt_irrefl, ite_false, Nat.sub_zero, Array.extract_size,
      Array.extract_size_left, Array.toList_empty, List.zip_nil_right] at hf
    obtain ⟨hEnv, hF0, hreach, hfa, hstk, hp0⟩ := hI
    -- The frame-reachability reset (no stack-polymorphic statement so far) keeps the state.
    replace hf := bind_ok (x := fun _ => StateT.modifyGet fun s =>
      (PUnit.unit, { s with reachable := !acc.2.2 })) hf
    obtain ⟨u0, σm, hm, hf⟩ := hf
    have hσm : σm = σ0 := by
      have hm' : σm = { σ0 with reachable := !acc.2.2 } := by
        cases hm; rfl
      rw [hm']
      cases σ0
      simp only at hreach
      subst hreach
      simp only [hp0, Bool.not_false]
    subst σm
    obtain ⟨g, σa, ha, hf⟩ := bind_ok (x := fun _ => StateT.get) hf
    cases ha
    obtain ⟨u, σb, hb', hf⟩ := bind_ok hf
    cases hb'
    -- The statement's elaboration, in either position: only the store changes, to a `Settled` tree.
    have hEnvb : EnvOk Γ { σ0 with holes := [], blockArgs := #[] } :=
      envOk_mod Γ σ0 _ rfl rfl rfl hEnv
    have hsyn : ∀ j' σc, elabWith (configWith fr cd) (embedInstr l e) env
        { σ0 with holes := [], blockArgs := #[] } = .ok (j', σc) →
        ∃ S', σc = { σ0 with holes := [], blockArgs := #[], store := S' } ∧ Settled S' Γ e j' ∧
          Frame σ0.store S' := by
      intro j' σc hc'
      obtain ⟨τ, S', hrun, hset, hF⟩ :=
        Proofs.elab_scalar (configWith fr cd) env Γ l dispatchFuel e c k' he (by omega) _ hEnvb
      unfold elabWith at hc'
      rw [hrun] at hc'; cases hc'
      exact ⟨S', rfl, hset, hF⟩
    have hchk : ∀ t j' σc, elabCheckedWith (configWith fr cd) t (embedInstr l e) env
        { σ0 with holes := [], blockArgs := #[] } = .ok (j', σc) →
        ∃ S', σc = { σ0 with holes := [], blockArgs := #[], store := S' } ∧ Settled S' Γ e j' ∧
          Frame σ0.store S' := by
      intro t j' σc hc'
      have hd : dispatchFuel = 99999 + 1 := rfl
      unfold elabCheckedWith at hc'
      rw [hd] at hc'
      exact elabChecked_scalar_settled fr cd Γ l he (by rw [hd] at hn; omega) t env hEnvb hc'
    have hdone : ∀ j' S', Settled S' Γ e j' → Frame σ0.store S' →
        SeqInv Γ σ.store (esDone ++ [e]) (acc.1.push j', acc.2.1 ++ j'.info.cells, acc.2.2)
          { σ0 with holes := [], blockArgs := #[], store := S' } := by
      intro j' S' hset hF
      refine ⟨Proofs.envOk_frame hEnvb hF, Proofs.UF.frame_trans hF0 hF, hreach, ?_, ?_, hp0⟩
      · simp only [Array.toList_push]
        exact forall₂_append (hfa.imp fun e τ h => Proofs.settled_frame hF e τ h)
          (List.Forall₂.cons hset List.Forall₂.nil)
      · simp [Array.toList_append, Array.toList_push, List.flatMap_append, hstk]
    rcases single with _ | t
    · simp only [Option.map] at hf
      obtain ⟨j', σc, hc', hf⟩ := bind_ok (x := elabWith (configWith fr cd) (embedInstr l e)) hf
      obtain ⟨S', rfl, hset, hF⟩ := hsyn j' σc hc'
      simp only [ReaderT.bind, StateT.bind, bind, Except.bind, StateT.get, pure, Except.pure,
        List.isEmpty_nil, Array.isEmpty_empty, hreach, ite_true, ReaderT.pure, StateT.pure,
        stackAfter, hpoly, hinl, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_or, Bool.false_eq_true, ite_false] at hf
      cases hf
      have hd := hdone j' S' hset hF; rw [hreach] at hd; exact ⟨_, rfl, hd⟩
    · simp only [Option.map] at hf
      split at hf
      · obtain ⟨j', σc, hc', hf⟩ :=
          bind_ok (x := elabCheckedWith (configWith fr cd) t (embedInstr l e)) hf
        obtain ⟨S', rfl, hset, hF⟩ := hchk t j' σc hc'
        simp only [ReaderT.bind, StateT.bind, bind, Except.bind, StateT.get, pure, Except.pure,
          List.isEmpty_nil, Array.isEmpty_empty, hreach, ite_true, ReaderT.pure, StateT.pure,
          stackAfter, hpoly, hinl, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_or, Bool.false_eq_true, ite_false] at hf
        cases hf
        have hd := hdone j' S' hset hF; rw [hreach] at hd; exact ⟨_, rfl, hd⟩
      · obtain ⟨j', σc, hc', hf⟩ := bind_ok (x := elabWith (configWith fr cd) (embedInstr l e)) hf
        obtain ⟨S', rfl, hset, hF⟩ := hsyn j' σc hc'
        simp only [ReaderT.bind, StateT.bind, bind, Except.bind, StateT.get, pure, Except.pure,
          List.isEmpty_nil, Array.isEmpty_empty, hreach, ite_true, ReaderT.pure, StateT.pure,
          stackAfter, hpoly, hinl, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_or, Bool.false_eq_true, ite_false] at hf
        cases hf
        have hd := hdone j' S' hset hF; rw [hreach] at hd; exact ⟨_, rfl, hd⟩
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, hF, hreach, hfa, hstk, hp⟩ := key
  exact ⟨by simpa using hfa, hstk, by simp [hreach, hp], hF⟩

theorem forIn_fixed {γ β : Type} (L : List γ) (f : γ → β → ElabM (ForInStep β)) (env : ModuleEnv)
    (σ : State) (hf : ∀ x ∈ L, ∀ b r σ'', f x b env σ = .ok (r, σ'') → σ'' = σ) :
    ∀ b r σ', forIn L b f env σ = .ok (r, σ') → σ' = σ := by
  induction L with
  | nil => intro b r σ' h; cases h; rfl
  | cons x L ih =>
    intro b r σ' h
    simp only [List.forIn_cons] at h
    obtain ⟨st, σ1, h1, h⟩ := bind_ok h
    cases hf x (by simp) b st σ1 h1
    cases st with
    | done b' => cases h; rfl
    | yield b' => exact ih (fun y hy => hf y (by simp [hy])) b' r σ' h

theorem checkValues_settled (hk : Hooks) (loc : Loc) (vals targets : Array Cell) (env : ModuleEnv)
    {σ σ' : State} {u : PUnit} (hv : ∀ v ∈ vals.toList, ∃ k, CellTy σ.store v k)
    (ht : ∀ t ∈ targets.toList, ∃ it, σ.store.get t = .valtype it)
    (h : checkValues hk loc vals targets env σ = .ok (u, σ')) : σ' = σ := by
  unfold checkValues at h
  split at h
  swap
  · obtain ⟨u0, σ1, h1, -⟩ := bind_ok h; cases h1
  simp only at h
  obtain ⟨u0, σ1, h1, h⟩ := bind_ok h
  cases h
  refine forIn_fixed _ _ env σ ?_ _ _ _ h1
  intro x hx b r σ'' hs
  obtain ⟨v, t⟩ := x
  have hmem := List.of_mem_zip hx
  obtain ⟨it, hit⟩ := ht t hmem.2
  obtain ⟨k, hvk⟩ := hv v hmem.1
  obtain ⟨g, σ2, h2, hs⟩ := bind_ok hs
  have hg : getT t env σ = .ok (σ.store.get t, σ) := rfl
  rw [hg, hit] at h2; cases h2
  have hs' : (checkWith hk loc v it >>= fun _ => pure (ForInStep.yield PUnit.unit) :
      ElabM (ForInStep PUnit)) env σ = .ok (r, σ'') := hs
  obtain ⟨w, σ3, h3, hs⟩ := bind_ok hs'
  have e3 := Fragment.checkWith_numeric _ _ it env hvk h3
  have e4 : σ'' = σ3 := by
    have hs2 : (pure (ForInStep.yield PUnit.unit) : ElabM (ForInStep PUnit)) env σ3 =
        .ok (r, σ'') := hs
    cases hs2; rfl
  rw [e4, e3]

theorem mapM_rets (loc : Loc) (env : ModuleEnv) : ∀ (results : List Wax.Full.ValType) {σ σ1 : State}
    {rets : List Cell},
    (results.mapM (fun r => do fresh (.valtype (← resolveValType loc r))) : ElabM (List Cell))
      env σ = .ok (rets, σ1) →
    σ1 = { σ with store := σ1.store } ∧ Frame σ.store σ1.store ∧
      ∀ t ∈ rets, ∃ it, σ1.store.get t = .valtype it
  | [], σ, σ1, rets, h => by
    cases h; exact ⟨rfl, Proofs.UF.frame_refl _, by simp⟩
  | r :: results, σ, σ1, rets, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, σa, ha, h⟩ := bind_ok h
    obtain ⟨t, σm, hm, ha⟩ := bind_ok ha
    cases Fragment.resolveValType_state loc r env hm
    cases ha
    obtain ⟨bs, σb, hb, h⟩ := bind_ok h
    cases h
    obtain ⟨e1, hF1, hc1⟩ := mapM_rets loc env results hb
    refine ⟨?_, Proofs.UF.frame_trans (Proofs.UF.make_frame _ _) hF1, ?_⟩
    · rw [e1]
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · obtain ⟨al, hal⟩ := hF1 _ _ (Proofs.UF.make_get_new σ.store (.valtype t))
        exact ⟨_, hal⟩
      · exact hc1 c hc

theorem withLabel_full {α : Type} (name : Option String) (targets : Option (Array Cell))
    (k : ElabM α) (env : ModuleEnv) {σ σ' : State} {x : α × LabelInfo}
    (h : withLabel name targets k env σ = .ok (x, σ')) :
    ∃ σa, k env { σ with labels := ⟨name, targets, [], false⟩ :: σ.labels } = .ok (x.1, σa) ∧
      σ'.store = σa.store := by
  unfold withLabel at h
  obtain ⟨g, σ1, h1, h⟩ := bind_ok h
  cases h1
  obtain ⟨u, σ2, h2, h⟩ := bind_ok h
  cases h2
  obtain ⟨a, σa, ha, h⟩ := bind_ok h
  obtain ⟨g2, σ3, h3, h⟩ := bind_ok h
  cases h3
  dsimp only at h
  rcases hl : σa.labels with _ | ⟨i, tail⟩ <;> simp only [hl] at h
  · obtain ⟨info, σ4, h4, h⟩ := bind_ok h
    cases h4
  · obtain ⟨info, σ4, h4, h⟩ := bind_ok h
    cases h4
    obtain ⟨u2, σ5, h5, h⟩ := bind_ok h
    cases h5
    cases h
    exact ⟨σa, ha, rfl⟩

theorem funcBody_scalar (fr : List (String × String × Bool)) (cd : Bool) (Γ : ScalarLocals)
    (results : List Wax.Full.ValType) {body : List (Instr Loc)} {es : List Wax.Instr}
    (hR : List.Forall₂ (StmtOf Γ) body es) (loc : Loc) (label : Option Label) (env : ModuleEnv)
    {σ σ' : State} {typed : List TypedInstr} (hP : EnvOk Γ σ)
    (h : funcBody (configWith fr cd) results body loc label env σ = .ok (typed, σ')) :
    List.Forall₂ (fun e τ => Settled σ'.store Γ e τ) es typed ∧ Frame σ.store σ'.store := by
  unfold funcBody at h
  obtain ⟨rets, σ1, h1, h⟩ := bind_ok h
  obtain ⟨e1, hF1, hrets⟩ := mapM_rets loc env results h1
  obtain ⟨u, σ2, h2, h⟩ := bind_ok h
  cases h2
  dsimp only at h
  split at h <;> obtain ⟨single, σ3, h3, h⟩ := bind_ok h
  all_goals
    have h3' : σ3 = { σ1 with returns := rets.toArray } := by
      first
        | (cases h3; rfl)
        | (obtain ⟨t, hm⟩ := Proofs.Body.map_ok h3
           exact Fragment.resolveValType_state _ _ env hm)
    subst h3'
    obtain ⟨x, σ4, h4, h⟩ := bind_ok h
    obtain ⟨σa, hseq, hst⟩ := withLabel_full _ _ _ env h4
    have hEnvb : EnvOk Γ { { σ1 with returns := rets.toArray } with
        labels := ⟨label.map (·.desc), some rets.toArray, [], false⟩ ::
          ({ σ1 with returns := rets.toArray }).labels } := by
      exact envOk_mod Γ { σ with store := σ1.store } _ rfl
        (show σ1.locals = σ.locals by rw [e1])
        (show σ1.uninit = σ.uninit by rw [e1]) (Proofs.envOk_frame hP hF1)
    obtain ⟨hfa, hstk, hreach, hFa⟩ := seqAt_scalar_settled fr cd Γ hR single env hEnvb hseq
    obtain ⟨⟨body', stack, reach⟩, info⟩ := x
    simp only at hfa hstk hreach hseq
    subst hreach
    -- Whether the last statement falls through is read from the state; no scalar tree is
    -- retagged.
    obtain ⟨g, σg, hg, h⟩ := bind_ok (x := fun _ => StateT.get) h
    cases hg
    have hrb : retagLastBlock body' stack σ4.reachable rets.toArray = false :=
      retagLastBlock_false fun τ hτ => by
        obtain ⟨e, -, hset⟩ := forall₂_mem_right hfa hτ
        exact settled_not_divergent hset
    simp only [ite_true, hrb, Bool.false_eq_true, ite_false] at h
    -- The values left on the stack are settled scalar cells; the targets are value types.
    have hv : ∀ v ∈ stack.toList, ∃ k, CellTy σ4.store v k := by
      intro v hvm
      rw [hstk, List.mem_flatMap] at hvm
      obtain ⟨τ, hτ, hvτ⟩ := hvm
      obtain ⟨e, he, hset⟩ := forall₂_mem_right hfa hτ
      obtain ⟨j, -, l, c, k, -, hc, -⟩ := forall₂_mem_right hR he
      obtain ⟨cell, hcells, hcell⟩ := Proofs.Checked.settled_nodeOk hset c k hc
      rw [hcells] at hvτ
      simp at hvτ
      subst hvτ
      exact ⟨k, hst ▸ hcell⟩
    have ht : ∀ t ∈ rets.toArray.toList, ∃ it, σ4.store.get t = .valtype it := by
      intro t htm
      obtain ⟨it, hit⟩ := hrets t (by simpa using htm)
      obtain ⟨al, hal⟩ := hFa t it hit
      exact ⟨_, hst ▸ hal⟩
    split at h
    · obtain ⟨u, σ5, h5, h⟩ := bind_ok h
      have e5 := checkValues_settled _ loc stack rets.toArray env hv ht h5
      have e6 : typed = body' ∧ σ' = σ5 := by
        have h' : (pure body' : ElabM (List TypedInstr)) env σ5 = .ok (typed, σ') := h
        cases h'; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := e6
      rw [e5, hst]
      exact ⟨hfa, Proofs.UF.frame_trans hF1 hFa⟩
    · obtain ⟨u, σ5, h5, -⟩ := bind_ok h
      cases h5

theorem elabFunc_scalar (fr : List (String × String × Bool)) (cd : Bool)
    (ps : List (Option Ident × Scalar)) (results : List Wax.Full.ValType) {body : List (Instr Loc)}
    {es : List Wax.Instr} (hR : List.Forall₂ (StmtOf (paramsΓ ps)) body es) (loc : Loc)
    (label : Option Label) (menv : ModuleEnv) {typed : List TypedInstr} {S : Store}
    (h : Elab.run menv (elabFuncWith (configWith fr cd) (toParams ps) results body loc label) =
      .ok (typed, S)) :
    List.Forall₂ (fun e τ => Settled S (paramsΓ ps) e τ) es typed ∧
      Frame (paramState ps).store S := by
  rw [Fragment.elab_run_entry] at h
  rcases hf : elabFuncWith (configWith fr cd) [] results body loc label menv (paramState ps) with
    _ | ⟨typed', σf⟩ <;> rw [hf] at h
  · cases h
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [Fragment.elabFuncWith_eq] at hf
  unfold withScope at hf
  obtain ⟨g, σ1, h1, hf⟩ := bind_ok hf
  cases h1
  obtain ⟨r, σ2, h2, hf⟩ := bind_ok hf
  obtain ⟨u, σ3, h3, h2⟩ := bind_ok h2
  cases h3
  obtain ⟨u', σ4, h4, hf⟩ := bind_ok hf
  cases h4
  cases hf
  exact funcBody_scalar (σ' := σ2) fr cd _ results hR loc label menv (envOk_entry ps) h2

end Silmaril.Wasm.Wax.Full.Fragment.Proofs.Function
