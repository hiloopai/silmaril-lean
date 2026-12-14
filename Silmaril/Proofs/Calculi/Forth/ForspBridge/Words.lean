module

public import Silmaril.Proofs.Calculi.Forth.ForspBridge.Group

/-! # Each emitted word implements a Forth transition -/

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open Embedding (Target Symbol Op encode cells)
open Elgot

universe v
variable {A N P W : Type} [DecidableEq N] {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (T : Target A N P) (h : Effects.HandlerM m A P W)
variable (ws : Code A N P) (s : List A) (ks : List (Code A N P)) (w : W)

private theorem continues {c : (Host A N P W).Config} (d : Effects.Config A N P W)
    (cert : Forsp.dispatch rules c = .transition (.more (config T d))) :
    group T h c = pure (.inr (config T d)) := by
  rw [groupStep, partEq, cert, pure_bind]
  simp only [ForspElgot.classify, partitionTransfer, boundary, Bool.false_eq_true, ↓reduceIte,
    Sum.elim_inl]

private theorem done :
    group T h (config T ⟨⟨[], s, []⟩, w⟩) = pure (.inl (.ok (store T ⟨s, w⟩))) :=
  advance T h (n := 1) (r := .inl (.inl (.ok (store T ⟨s, w⟩)))) rfl

private theorem ret :
    group T h (config T ⟨⟨[], s, ws :: ks⟩, w⟩) = pure (.inr (config T ⟨⟨ws, s, ks⟩, w⟩)) :=
  continues T h _ rfl

private theorem lit (a : A) :
    group T h (config T ⟨⟨.lit a :: ws, s, ks⟩, w⟩) =
      pure (.inr (config T ⟨⟨ws, a :: s, ks⟩, w⟩)) :=
  continues T h _ rfl

private theorem emptyBranch (y n : N) :
    group T h (config T ⟨⟨.branch y n :: ws, [], ks⟩, w⟩) =
      pure (.inl (.error (.underflow, ⟨T.env, [.closure (Embedding.call n .nil) T.env,
        .closure (Embedding.call y .nil) T.env], w⟩))) := by
  apply advance T h (n := 4) (r := .inl (.inl (.error _)))
  rfl

private theorem branch (y n : N) (a : A) :
    group T h (config T ⟨⟨.branch y n :: ws, a :: s, ks⟩, w⟩) =
      pure (.inr (config T ⟨⟨[.call (if T.test a then y else n)], s, ws :: ks⟩, w⟩)) := by
  let c (v : Embedding.Value A N P) : (Host A N P W).Config :=
    ⟨.force v (encode ws), store T ⟨s, w⟩, ks.map fun k => (encode k, T.env)⟩
  let cl (i : N) : Embedding.Value A N P := .closure (Embedding.call i .nil) T.env
  have prep : quiet T 4 (config T ⟨⟨.branch y n :: ws, a :: s, ks⟩, w⟩) =
      some (.inr (c (if T.test a then cl y else cl n))) := by rfl
  rw [advance T h prep]
  cases T.test a <;> exact continues T h _ rfl

private theorem call (n : N) :
    group T h (config T ⟨⟨.call n :: ws, s, ks⟩, w⟩) =
      match lookup n T.entries with
      | none => pure (.inl (.error (.unbound (.name n), store T ⟨s, w⟩)))
      | some b => pure (.inr (config T ⟨⟨b, s, ws :: ks⟩, w⟩)) := by
  let st := store T ⟨s, w⟩
  let frames := ks.map fun k => (encode k, T.env)
  let atName (b : Embedding.Value A N P) : (Host A N P W).Config :=
    ⟨.force b (.pair (.sym .enter) (encode ws)), st, frames⟩
  have hd : Forsp.dispatch rules (config T ⟨⟨.call n :: ws, s, ks⟩, w⟩) =
      match Forsp.lookup (.name n) T.env with
      | some v => .transition (.more (atName v))
      | none => .transition (.error (.unbound (.name n)) st) := by
        simp [Forsp.dispatch, config, encode, Embedding.emit, Embedding.call, rules, store,
          atName, st, frames, Forsp.EnvOps.lookup, Effects.Config.store]
        cases Forsp.lookup (.name n) T.env <;> rfl
  rw [groupStep, partEq, hd, T.lookup_env]
  cases lookup n T.entries with
  | none => exact pure_bind _ _
  | some b =>
    let enter : (Host A N P W).Config :=
      ⟨.force (.closure (encode b) T.env) (encode ws), st, frames⟩
    have prep : quiet T 3 (atName (encode b)) = some (.inr enter) := by
      cases b with
      | nil => rfl
      | cons cmd _ => cases cmd <;> rfl
    rw [Option.map_some, pure_bind]
    change group T h (atName (encode b)) = _
    rw [advance T h prep]
    exact continues T h _ rfl

private theorem prim (p : P) :
    group T h (config T ⟨⟨.prim p :: ws, s, ks⟩, w⟩) = h p ⟨s, w⟩ >>= fun
      | .ok t => pure (.inr (config T ⟨⟨ws, t.stack, ks⟩, t.world⟩))
      | .error e t => pure (.inl (.error (Embedding.fault e, store T t))) := by
  let c : (Host A N P W).Config :=
    ⟨.force (.prim (.user p)) (encode ws), store T ⟨s, w⟩, ks.map fun k => (encode k, T.env)⟩
  have prep : quiet T 3 (config T ⟨⟨.prim p :: ws, s, ks⟩, w⟩) = some (.inr c) := rfl
  rw [advance T h prep, Sum.elim_inr, groupStep, partEq,
    show Forsp.dispatch rules c = .request (.user p) (encode ws) from rfl]
  have user : forward T h (.user p) c.store = inject T.env <$> h p ⟨s, w⟩ := by
    simp only [forward, c, store, Embedding.unpack_cells]
  simp only [user, bind_map_left, bind_assoc, pure_bind]
  congr 1
  funext r
  cases r with
  | error e t => rfl
  | ok t =>
    let d : Effects.Config A N P W := ⟨⟨ws, t.stack, ks⟩, t.world⟩
    change Sum.elim pure (group T h) (partitionTransfer inner (.inr (config T d))) = _
    rw [partitionTransfer, boundary]
    rfl

/-- Both layers agree in all continuations respecting raw exits. -/
theorem observeGroup {B : Type} (k : Exit A N P W → m B) (l : Effects.Reply A W → m B)
    (agree : ∀ r o, Represents T r o → k o = l r) (more : (Host A N P W).Config → m B)
    (c : Effects.Config A N P W) :
    (group T h (config T c) >>= Sum.elim k more) =
      (Effects.stepM (source T) h c >>= Sum.elim l (more ∘ config T)) := by
  rcases c with ⟨⟨ws, s, ks⟩, w⟩
  cases ws with
  | nil =>
    cases ks with
    | nil =>
      simp only [done, Effects.stepM, Effects.dispatch, pure_bind, Sum.elim_inl]
      exact agree _ _ (.ok _)
    | cons _ _ => simp [ret, Effects.stepM, Effects.dispatch]
  | cons cmd ws =>
    cases cmd with
    | lit a => simp [lit, Effects.stepM, Effects.dispatch]
    | call n =>
      rw [call]
      simp only [Effects.stepM, Effects.dispatch, source]
      cases lookup n T.entries with
      | none => simp only [pure_bind, Sum.elim_inl]; exact agree _ _ (.unbound _ _)
      | some b => simp
    | branch y n =>
      cases s with
      | nil =>
        simp only [emptyBranch, Effects.stepM, Effects.dispatch, pure_bind, Sum.elim_inl]
        exact agree _ _ (.branch y n w)
      | cons _ _ => simp [branch, Effects.stepM, Effects.dispatch, source]; rfl
    | prim p =>
      simp only [prim, Effects.stepM, Effects.dispatch, Effects.Config.store, bind_assoc, pure_bind]
      congr 1
      funext r
      cases r with
      | ok t => simp [Effects.resume]
      | error e t => simp only [pure_bind]; exact agree _ _ (.error e t)

end Silmaril.Calculi.Forth.ForspBridge.Proofs
