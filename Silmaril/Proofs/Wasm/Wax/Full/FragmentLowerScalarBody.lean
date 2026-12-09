module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Thms
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Checked.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarSequence
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarTyping

/-! # Proofs: scalar function bodies

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Body.Thms` for the statements.

* `resolveValType_state`: resolving a value type only reads the module environment.
* `funcBody_body`: `funcBody` unfolded up to its `elabSeqAt` call:
  - the result cells (`mapM` of `fresh`) are frames;
  - `returns` and the body label touch no field an invariant `P` reads.
* `elabFunc_scalar_body`: `elab_run_entry`, then `withScope`, then `funcBody_body` from
  `paramState`, then `elabSeqAt_scalar_frame`.
-/

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs.Body

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Fragment.Proofs.Seq

theorem go_state (loc : Loc) (E : ModuleEnv) : ∀ (n : Nat) (t : Wax.Full.ValType)
    (first : Option String) (env : ModuleEnv) {σ σ' : State} {r : IValType},
    resolveValType.go loc E n t first env σ = .ok (r, σ') → σ' = σ := by
  intro n
  induction n with
  | zero => intro t first env σ σ' r h; cases h
  | succ n ih =>
    intro t first env σ σ' r h
    cases t
    case «alias» a =>
      simp only [resolveValType.go] at h
      rcases hl : E.aliases.lookup a.desc with _ | t' <;> simp only [hl] at h
      · cases h
      · exact ih _ _ env h
    all_goals (cases h; rfl)

theorem resolveValType_state (loc : Loc) (t : Wax.Full.ValType) (env : ModuleEnv) {σ σ' : State}
    {r : IValType} (h : resolveValType loc t env σ = .ok (r, σ')) : σ' = σ :=
  go_state loc env _ t none env h

theorem mapM_keeps {α β : Type} (Q : State → State → Prop) (hrefl : ∀ σ, Q σ σ)
    (htrans : ∀ a b c, Q a b → Q b c → Q a c) (f : α → ElabM β) (hf : ∀ a, Keeps Q (f a)) :
    ∀ l : List α, Keeps Q (l.mapM f)
  | [] => by intro env σ a σ' h; cases h; exact hrefl σ
  | a :: l => by
    intro env σ r σ' h
    rw [List.mapM_cons] at h
    obtain ⟨b, σ1, h1, h⟩ := bind_ok h
    obtain ⟨bs, σ2, h2, h⟩ := bind_ok h
    cases h
    exact htrans _ _ _ (hf a env σ b σ1 h1) (mapM_keeps Q hrefl htrans f hf l env σ1 bs σ' h2)

theorem map_ok {α β : Type} {f : α → β} {x : ElabM α} {env : ModuleEnv} {σ σ' : State} {b : β}
    (h : (f <$> x) env σ = .ok (b, σ')) : ∃ a, x env σ = .ok (a, σ') := by
  simp only [Functor.map, StateT.map, Except.map, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  · next v hv =>
    cases h
    exact ⟨v.1, hv⟩

theorem withLabel_body {α : Type} (name : Option String) (targets : Option (Array Cell))
    (k : ElabM α) (env : ModuleEnv) {σ σ' : State} {x : α × LabelInfo}
    (h : withLabel name targets k env σ = .ok (x, σ')) :
    ∃ a σa, k env { σ with labels := ⟨name, targets, [], false⟩ :: σ.labels } = .ok (a, σa) := by
  unfold withLabel at h
  obtain ⟨g, σ1, h1, h⟩ := bind_ok h
  cases h1
  obtain ⟨u, σ2, h2, h⟩ := bind_ok h
  cases h2
  obtain ⟨a, σa, ha, -⟩ := bind_ok h
  exact ⟨a, σa, ha⟩

theorem funcBody_body (cfg : Config) (results : List Wax.Full.ValType) (body : List (Instr Loc))
    (loc : Loc) (label : Option Label) (P : State → Prop)
    (hPmod : ∀ σ σ' : State, σ'.store = σ.store → σ'.locals = σ.locals →
      σ'.uninit = σ.uninit → P σ → P σ')
    (hPframe : ∀ (σ : State) (S' : Store), P σ → Frame σ.store S' → P { σ with store := S' })
    (env : ModuleEnv) {σ σ' : State} {r : List TypedInstr} (hP : P σ)
    (h : funcBody cfg results body loc label env σ = .ok (r, σ')) :
    ∃ single σb res σa, P σb ∧ Frame σ.store σb.store ∧
      (mkHooks cfg).elabSeqAt single body env σb = .ok (res, σa) := by
  unfold funcBody at h
  obtain ⟨rets, σ1, h1, h⟩ := bind_ok h
  have k1 : FrameKeep P σ σ1 := by
    refine mapM_keeps (FrameKeep P) (frameKeep_refl P) (frameKeep_trans P) _ ?_ results env σ rets
      σ1 h1
    intro r0 env0 σa c σb hr
    obtain ⟨t, σm, hm, hr⟩ := bind_ok hr
    cases resolveValType_state loc r0 env0 hm
    cases hr
    exact fun hPa => ⟨hPframe _ _ hPa (Proofs.UF.make_frame _ _), Proofs.UF.make_frame _ _⟩
  obtain ⟨hP1, hF1⟩ := k1 hP
  obtain ⟨u, σ2, h2, h⟩ := bind_ok h
  cases h2
  dsimp only at h
  have hP2 : P { σ1 with returns := rets.toArray } := hPmod σ1 _ rfl rfl rfl hP1
  split at h <;> obtain ⟨single, σ3, h3, h⟩ := bind_ok h
  all_goals
    have h3' : σ3 = { σ1 with returns := rets.toArray } := by
      first
        | (cases h3; rfl)
        | (obtain ⟨t, hm⟩ := map_ok h3
           exact resolveValType_state _ _ env hm)
    subst h3'
    obtain ⟨x, σ4, h4, -⟩ := bind_ok h
    obtain ⟨res, σa, ha⟩ := withLabel_body _ _ _ env h4
    refine ⟨single, _, res, σa, ?_, ?_, ha⟩
    · exact hPmod { σ1 with returns := rets.toArray } _ rfl rfl rfl hP2
    · exact hF1

theorem elabFunc_scalar_body (fr : List (String × String × Bool)) (cd : Bool)
    (ps : List (Option Ident × Scalar)) (results : List Wax.Full.ValType) (body : List (Instr Loc))
    (loc : Loc) (label : Option Label) (menv : ModuleEnv) {typed : List TypedInstr} {S : Store}
    (hbody : ∀ j ∈ body, CheckedScalarStmt (paramsΓ ps) j)
    (h : Elab.run menv (elabFuncWith (configWith fr cd) (toParams ps) results body loc label) =
      .ok (typed, S)) :
    ∃ single σb res σa, EnvOk (paramsΓ ps) σb ∧ Frame (paramState ps).store σb.store ∧
      (mkHooks (configWith fr cd)).elabSeqAt single body menv σb = .ok (res, σa) ∧
      Frame (paramState ps).store σa.store := by
  rw [Fragment.elab_run_entry] at h
  rcases hf : elabFuncWith (configWith fr cd) [] results body loc label menv (paramState ps) with
    _ | ⟨typed', σ'⟩ <;> rw [hf] at h
  · cases h
  rw [elabFuncWith_eq] at hf
  unfold withScope at hf
  obtain ⟨g, σ1, h1, hf⟩ := bind_ok hf
  cases h1
  obtain ⟨r, σ2, h2, -⟩ := bind_ok hf
  obtain ⟨u, σ3, h3, h2⟩ := bind_ok h2
  cases h3
  obtain ⟨single, σb, res, σa, hP, hF, hseq⟩ :=
    funcBody_body _ results body loc label (EnvOk (paramsΓ ps)) (envOk_mod _)
      (fun _ _ h hf => Fragment.envOk_frame h hf) menv (envOk_entry ps) h2
  exact ⟨single, σb, res, σa, hP, hF, hseq,
    Proofs.UF.frame_trans hF (elabSeqAt_scalar_frame fr cd hbody single hP hseq)⟩

end Silmaril.Wasm.Wax.Full.Fragment.Proofs.Body
