module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Checked.Defs
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarSequence
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarTyping

/-! # Proofs: scalar statements in check position

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Checked.Thms` for the statements.

* `checkWith_numeric`: `checkWith` on a cell settled at a scalar type only reads the store.
* `elabChecked_scalar_keeps`: `elabCheckedAt` unfolded. The lanes' check modes are a `forIn`
  with early return, kept statement by statement. The synthesized tree is `Settled`
  (`elab_scalar`), and its single cell is checked by `checkWith_numeric`.
* `control_checked_none`, `handlers_checked_none`, `gc_elabChecked_none`: the production check
  modes decline scalar shapes. The gc one does so through its total syntactic guard
  (`GC.constructForm`), before the partial `GC.construct?`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs.Checked

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Fragment.Proofs.Seq

theorem settled_nodeOk {S : Store} {Γ : ScalarLocals} {e : Wax.Instr} {τ : TypedInstr}
    (h : Settled S Γ e τ) : NodeOk S Γ e τ := by
  cases e <;> simp only [Settled] at h <;> exact h.2.2

theorem checkWith_numeric (hk : Hooks) (loc : Loc) {c : Cell} {k : Scalar} (t : IValType)
    (env : ModuleEnv) {σ σ' : State} {u : PUnit} (hc : CellTy σ.store c k)
    (h : checkWith hk loc c t env σ = .ok (u, σ')) : σ' = σ := by
  obtain ⟨al, hc⟩ := hc
  have hg : getT c env σ = .ok (σ.store.get c, σ) := rfl
  rw [hc] at hg
  simp only [checkWith, check, bind, ReaderT.bind, StateT.bind, Except.bind, hg] at h
  rcases t with ⟨tt, ta⟩
  cases k <;> cases tt <;>
    simp only [Scalar.full, hg, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
      StateT.pure, Except.pure, Wax.Full.ValType.same, fail, throw, throwThe,
      MonadExceptOf.throw, ReaderT.read, read, MonadReader.read] at h <;>
    (repeat' split at h) <;> (try cases h) <;> (try rfl)


theorem elabChecked_scalar_keeps (cfg : Config) (Γ : ScalarLocals) (l : Loc) {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} (he : scalarCode Γ e = some (c, k)) {n : Nat}
    (hn : scalarDepth e < n) (t : IValType)
    (hck : ∀ ck ∈ cfg.checked, ∀ hooks, Keeps (FrameKeep (EnvOk Γ)) (ck hooks t (embedInstr l e))) :
    Keeps (FrameKeep (EnvOk Γ)) (elabCheckedAt cfg (n + 1) t (embedInstr l e)) := by
  intro env σ r σ' h hP
  simp only [elabCheckedAt, elabCheckedDescWith, bind, ReaderT.bind, StateT.bind,
    Except.bind] at h
  split at h
  · cases h
  next v hv =>
  obtain ⟨hP1, hF1⟩ := forIn_keeps (FrameKeep (EnvOk Γ)) (frameKeep_refl _) (frameKeep_trans _) _
    cfg.checked (fun ck hmem acc => by
      refine keeps_rbind _ (frameKeep_trans _) (hck ck hmem _) (fun x => ?_)
      split <;> exact keeps_rpure _ (frameKeep_refl _) _) _ env σ v.1 v.2 hv hP
  rcases hv1 : v.1.1 with _ | r0 <;> simp only [hv1] at h
  · obtain ⟨τ, S', hrun, hset, hF2⟩ := Proofs.elab_scalar cfg env Γ l n e c k he hn v.2 hP1
    obtain ⟨i', σ1, h1, h⟩ := bind_ok (x := elabAt cfg n (embedInstr l e)) h
    rw [hrun] at h1; cases h1
    obtain ⟨cell, hcells, hcell⟩ := settled_nodeOk hset c k he
    obtain ⟨u, σ2, h2, h⟩ := bind_ok (x := one τ) h
    have hone : one τ env { v.2 with store := S' } = .ok (cell, { v.2 with store := S' }) := by
      simp only [one, hcells]; rfl
    rw [hone] at h2; cases h2
    obtain ⟨w, σ3, h3, h⟩ := bind_ok h
    have := checkWith_numeric _ _ t env (σ := { v.2 with store := S' }) hcell h3
    subst this
    cases h
    exact ⟨Proofs.envOk_frame hP1 hF2, Proofs.UF.frame_trans hF1 hF2⟩
  · cases h; exact ⟨hP1, hF1⟩
theorem scalar_shape {Γ : ScalarLocals} {e : Wax.Instr} {c k} (he : scalarCode Γ e = some (c, k)) :
    (∃ x, e = .get x) ∨ (∃ o a b, e = .binop o a b) ∨ (∃ o a, e = .unop o a) := by
  cases e <;> simp_all [scalarCode]

theorem control_checked_none (hooks : Hooks) (t : IValType) (l : Loc) {Γ : ScalarLocals}
    {e : Wax.Instr} {c k} (he : scalarCode Γ e = some (c, k)) :
    Control.checked hooks t (embedInstr l e) = pure none := by
  rcases scalar_shape he with ⟨x, rfl⟩ | ⟨o, a, b, rfl⟩ | ⟨o, a, rfl⟩ <;> rfl

theorem handlers_checked_none (hooks : Hooks) (t : IValType) (l : Loc) {Γ : ScalarLocals}
    {e : Wax.Instr} {c k} (he : scalarCode Γ e = some (c, k)) :
    Handlers.checked hooks t (embedInstr l e) = pure none := by
  rcases scalar_shape he with ⟨x, rfl⟩ | ⟨o, a, b, rfl⟩ | ⟨o, a, rfl⟩ <;> rfl
theorem keeps_pure_none (P : State → Prop) {α : Type} :
    Keeps (FrameKeep P) (pure (none : Option α) : ElabM (Option α)) := by
  intro env σ a σ' h; cases h; exact frameKeep_refl P σ

/-- The gc check mode's syntactic guard rejects scalar shapes. -/
theorem constructForm_scalar (l : Loc) {Γ : ScalarLocals} {e : Wax.Instr} {c k}
    (he : scalarCode Γ e = some (c, k)) : GC.constructForm (embedInstr l e).desc = false := by
  rcases scalar_shape he with ⟨x, rfl⟩ | ⟨o, a, b, rfl⟩ | ⟨o, a, rfl⟩ <;> rfl

/-- So the gc check mode declines scalar statements, without entering `GC.construct?`. -/
theorem gc_elabChecked_none (G : GC.GCEnv) (recur : GC.Recur) (t : IValType) (l : Loc)
    {Γ : ScalarLocals} {e : Wax.Instr} {c k} (he : scalarCode Γ e = some (c, k)) :
    GC.elabChecked? G recur t (embedInstr l e) = none := by
  simp only [GC.elabChecked?, constructForm_scalar l he, Bool.false_eq_true, ↓reduceIte]

theorem config_checked_keeps (fr : List (String × String × Bool)) (cd : Bool) (P : State → Prop)
    (t : IValType) (l : Loc) {Γ : ScalarLocals} {e : Wax.Instr} {c k}
    (he : scalarCode Γ e = some (c, k)) :
    ∀ ck ∈ (configWith fr cd).checked, ∀ hooks,
      Keeps (FrameKeep P) (ck hooks t (embedInstr l e)) := by
  intro ck hck hooks
  simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hck
  rcases hck with rfl | rfl | rfl
  · rw [control_checked_none hooks t l he]; exact keeps_pure_none P
  · intro env σ a σ' h hP
    simp only [GC.checkedMode, GC.checkedWith, bind, ReaderT.bind,
      StateT.bind, Except.bind, read, MonadReader.read, ReaderT.read, pure, ReaderT.pure,
      StateT.pure, Except.pure] at h
    have hr : (readThe ModuleEnv : ElabM ModuleEnv) env σ = .ok (env, σ) := rfl
    rw [hr] at h
    simp only at h
    rw [gc_elabChecked_none _ hooks.elabInstr t l he] at h
    cases h; exact ⟨hP, Proofs.UF.frame_refl _⟩
  · rw [handlers_checked_none hooks t l he]; exact keeps_pure_none P
theorem seqAt_scalar_frame (fr : List (String × String × Bool)) (cd : Bool) {Γ : ScalarLocals}
    {body : List (Instr Loc)} (hbody : ∀ j ∈ body, CheckedScalarStmt Γ j) (single : Option IValType)
    {menv : ModuleEnv} {σ σ' : State} {res : List TypedInstr × Array Cell × Bool}
    (henv : EnvOk Γ σ)
    (h : (mkHooks (configWith fr cd)).elabSeqAt single body menv σ = .ok (res, σ')) :
    Frame σ.store σ'.store := by
  refine seqWith_frame (EnvOk Γ) (envOk_mod Γ) (fun _ _ h hf => Proofs.envOk_frame h hf)
    (elabWith (configWith fr cd)) body (fun j hj => ?_) _ (fun t ck htr j hj => ?_) #[] menv σ σ'
    res henv h
  · obtain ⟨l, e, c, k, rfl, he, hn⟩ := hbody j hj
    exact elab_scalar_keeps _ Γ _ ⟨l, e, c, k, rfl, he, by omega⟩
  · obtain ⟨l, e, c, k, rfl, he, hn⟩ := hbody j hj
    cases single with
    | none => cases htr
    | some t0 =>
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at htr
    rw [← htr.2]
    have hd : dispatchFuel = 99999 + 1 := rfl
    unfold elabCheckedWith
    rw [hd]
    exact elabChecked_scalar_keeps _ Γ l he (by rw [hd] at hn; omega) t
      (config_checked_keeps fr cd _ t l he)

end Silmaril.Wasm.Wax.Full.Fragment.Proofs.Checked
