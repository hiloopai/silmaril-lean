module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Defs
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarTyping

/-! # Proofs: statement sequencing keeps settled cells

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Thms` for the statements.

* `Keeps` combinators for the elaboration monad: `bind`, `get`, `modify`, `ite`, `fail`,
  `fresh`, and `forIn` over lists and ranges.
* `seqWith_frame`: the production sequencer `Elab.seqWith`, unfolded and decomposed. Its loop
  keeps `FrameKeep P` statement by statement. The steps before and after the loop touch only
  `reachable`, `holes`, `blockArgs`, `locals` and `uninit`, never the store.
* `elab_scalar_keeps`: a scalar statement keeps `FrameKeep (EnvOk Γ)` (`elab_scalar`).
-/

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs.Seq

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab

theorem bind_ok {α β : Type} {x : ElabM α} {f : α → ElabM β} {env : ModuleEnv} {σ σ' : State}
    {b : β} (h : (x >>= f) env σ = .ok (b, σ')) :
    ∃ a σ1, x env σ = .ok (a, σ1) ∧ f a env σ1 = .ok (b, σ') := by
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next v hv => exact ⟨v.1, v.2, hv, h⟩

theorem forIn_keeps {α β : Type} (Q : State → State → Prop) (hrefl : ∀ σ, Q σ σ)
    (htrans : ∀ a b c, Q a b → Q b c → Q a c) (f : α → β → ElabM (ForInStep β)) :
    ∀ (xs : List α), (∀ x ∈ xs, ∀ acc, Keeps Q (f x acc)) → ∀ (init : β), Keeps Q (forIn xs init f)
  | [], _, init => by
    intro env σ a σ' h
    simp only [List.forIn_nil] at h
    cases h; exact hrefl σ
  | x :: xs, hf, init => by
    intro env σ a σ' h
    simp only [List.forIn_cons] at h
    obtain ⟨r, σ1, h1, h2⟩ := bind_ok h
    have q1 := hf x (by simp) init env σ r σ1 h1
    cases r with
    | done b => cases h2; exact q1
    | yield b =>
      exact htrans _ _ _ q1 (forIn_keeps Q hrefl htrans f xs
        (fun y hy acc => hf y (by simp [hy]) acc) b env σ1 a σ' h2)

theorem range_forIn_keeps {β : Type} (Q : State → State → Prop) (hrefl : ∀ σ, Q σ σ)
    (htrans : ∀ a b c, Q a b → Q b c → Q a c) (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → ElabM (ForInStep β)) (hf : ∀ i acc, Keeps Q (f i acc)) :
    Keeps Q (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_keeps Q hrefl htrans f _ (fun i _ acc => hf i acc) init

section
variable (Q : State → State → Prop) (hrefl : ∀ σ, Q σ σ) (htrans : ∀ a b c, Q a b → Q b c → Q a c)
include hrefl

omit hrefl in
theorem keeps_fail {α : Type} (l : Loc) (m : String) : Keeps Q (fail l m : ElabM α) := by
  intro env σ b σ' h; cases h

omit hrefl in
theorem keeps_fresh (v : InferredType) (hv : ∀ σ, Q σ { σ with store := (σ.store.make v).2 }) :
    Keeps Q (fresh v) := by
  intro env σ b σ' h; cases h; exact hv σ

omit hrefl in
include htrans in
theorem keeps_rbind {α β : Type} {x : ElabM α} {f : α → ElabM β} (hx : Keeps Q x)
    (hf : ∀ a, Keeps Q (f a)) : Keeps Q (ReaderT.bind x f) := by
  intro env σ b σ' h
  obtain ⟨a, σ1, h1, h2⟩ := bind_ok (x := x) (f := f) h
  exact htrans _ _ _ (hx env σ a σ1 h1) (hf a env σ1 b σ' h2)

theorem keeps_sget : Keeps Q ((fun _ => StateT.get) : ElabM State) := by
  intro env σ b σ' h; cases h; exact hrefl σ

theorem keeps_rpure {α : Type} (a : α) : Keeps Q (ReaderT.pure a : ElabM α) := by
  intro env σ b σ' h; cases h; exact hrefl σ

omit hrefl in
theorem keeps_smodifyGet {α : Type} (f : State → α × State) (hf : ∀ σ, Q σ (f σ).2) :
    Keeps Q ((fun _ => StateT.modifyGet f) : ElabM α) := by
  intro env σ b σ' h
  have h' : f σ = (b, σ') := by
    simpa only [StateT.modifyGet, pure, Except.pure, Except.ok.injEq] using h
  have := hf σ
  rwa [h'] at this

/-- Reading the module environment keeps the state. -/
private theorem keeps_read : Keeps Q (read : ElabM ModuleEnv) := by
  intro env σ b σ' h; cases h; exact hrefl σ

omit hrefl in
theorem keeps_ite {α : Type} (c : Prop) [Decidable c] {x y : ElabM α} (hx : Keeps Q x)
    (hy : Keeps Q y) : Keeps Q (if c then x else y) := by
  split <;> assumption

end

theorem frameKeep_refl (P : State → Prop) : ∀ σ, FrameKeep P σ σ :=
  fun _ h => ⟨h, Proofs.UF.frame_refl _⟩

theorem frameKeep_trans (P : State → Prop) : ∀ a b c, FrameKeep P a b → FrameKeep P b c →
    FrameKeep P a c := by
  intro a b c h1 h2 ha
  obtain ⟨hb, f1⟩ := h1 ha
  obtain ⟨hc, f2⟩ := h2 hb
  exact ⟨hc, Proofs.UF.frame_trans f1 f2⟩

-- One step of a `Keeps (FrameKeep P)` goal on the unfolded body of `seqWith`'s loop. It
-- refers to the hypotheses `hPmod`, `hPframe`, `hrec`, `htr` and `hmem` of `seqWith_frame` by
-- name, hence `hygiene false`.
set_option hygiene false in
macro "keeps_step" : tactic => `(tactic| first
  | (refine keeps_rbind _ (frameKeep_trans _) ?_ (fun _ => ?_))
  | apply keeps_sget _ (frameKeep_refl _)
  | apply keeps_rpure _ (frameKeep_refl _)
  | apply keeps_read _ (frameKeep_refl _)
  | (apply keeps_smodifyGet; exact fun σ hP => ⟨hPmod σ _ rfl rfl rfl hP, Proofs.UF.frame_refl _⟩)
  | (apply keeps_ite)
  | (split)
  | apply keeps_fail
  | exact hrec _ hmem
  | exact htr _ _ rfl _ hmem
  | (refine range_forIn_keeps _ (frameKeep_refl _) (frameKeep_trans _) _ _ _ (fun _ _ => ?_))
  | (apply keeps_fresh; exact fun σ hP => ⟨hPframe σ _ hP (Proofs.UF.make_frame _ _),
      Proofs.UF.make_frame _ _⟩)
  | (dsimp (config := { zeta := true }) only))

theorem seqWith_frame (P : State → Prop)
    (hPmod : ∀ σ σ' : State, σ'.store = σ.store → σ'.locals = σ.locals → σ'.uninit = σ.uninit →
      P σ → P σ')
    (hPframe : ∀ (σ : State) (S' : Store), P σ → Frame σ.store S' → P { σ with store := S' })
    (recur : Instr Loc → ElabM TypedInstr) (body : List (Instr Loc))
    (hrec : ∀ j ∈ body, Keeps (FrameKeep P) (recur j))
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (htr : ∀ t ck, trailing = some (t, ck) → ∀ j ∈ body, Keeps (FrameKeep P) (ck t j))
    (initial : Array Cell) (env : ModuleEnv) (σ σ' : State)
    (res : List TypedInstr × Array Cell × Bool)
    (hP : P σ) (h : seqWith recur body trailing initial env σ = .ok (res, σ')) :
    Frame σ.store σ'.store := by
  unfold seqWith seqWithStep at h
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure] at h
  split at h
  · cases h
  · next v hv =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hP1 : P { σ with reachable := true } := hPmod σ _ rfl rfl rfl hP
    refine (forIn_keeps (FrameKeep P) (frameKeep_refl P) (frameKeep_trans P) _ _ ?_ _ env _ _ _ hv
      hP1).2
    intro x hx acc
    have hmem : x.1 ∈ body := List.fst_mem_of_mem_zipIdx hx
    repeat' keeps_step


theorem elab_scalar_keeps (cfg : Config) (Γ : ScalarLocals) (j : Instr Loc)
    (hj : ScalarStmt Γ j) : Keeps (FrameKeep (EnvOk Γ)) (elabAt cfg dispatchFuel j) := by
  obtain ⟨l, e, c, k, rfl, he, hn⟩ := hj
  intro env σ a σ' h hP
  obtain ⟨τ, S', hrun, -, hF⟩ := Proofs.elab_scalar cfg env Γ l dispatchFuel e c k he hn σ hP
  rw [hrun] at h
  cases h
  exact ⟨Proofs.envOk_frame hP hF, hF⟩

theorem envOk_mod (Γ : ScalarLocals) : ∀ σ σ' : State, σ'.store = σ.store →
    σ'.locals = σ.locals → σ'.uninit = σ.uninit → EnvOk Γ σ → EnvOk Γ σ' := by
  intro σ σ' hs hl hu h x i k hx
  obtain ⟨li, h1, h2, h3⟩ := h x i k hx
  exact ⟨li, hl ▸ h1, hs ▸ h2, hu ▸ h3⟩

theorem envOk_frame {Γ : ScalarLocals} {σ : State} {S' : Store} (h : EnvOk Γ σ)
    (hf : Frame σ.store S') : EnvOk Γ { σ with store := S' } := Proofs.envOk_frame h hf

theorem settled_frame {S S' : Store} {Γ : ScalarLocals} (hf : Frame S S') (e : Wax.Instr)
    (τ : TypedInstr) (h : Settled S Γ e τ) : Settled S' Γ e τ := Proofs.settled_frame hf e τ h

end Silmaril.Wasm.Wax.Full.Fragment.Proofs.Seq
