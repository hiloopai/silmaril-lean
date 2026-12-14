module

public import Silmaril.Calculi.Forth.ForspBridge.Defs
public import Silmaril.Calculi.Forth.Embedding.Thms
public import Silmaril.Calculi.ForspElgot.Defs
public import Silmaril.Semantics.Elgot.Partition.Thms

/-! # Iteration up to the next compiled word boundary -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open Embedding (Target Symbol Op encode cells)
open Elgot

universe v
variable {A N P W : Type} {m : Type → Type v}

/-- A branch starts with two computation lists. Its second list alone,
the three administrative symbols, and force states are internal. -/
def inner (c : (Host A N P W).Config) : Bool :=
  match c.ctrl with
  | .code .nil | .code (.pair (.data _) ..) | .code (.pair (.prim _) ..)
  | .code (.pair (.sym (.name _)) ..)
  | .code (.pair (.pair ..) (.pair (.pair ..) ..) _) => false
  | _ => true

theorem boundary (T : Target A N P) (c : Effects.Config A N P W) :
    inner (config T c) = false := by
  rcases c with ⟨⟨_ | ⟨cmd, ws⟩, s, k⟩, w⟩
  · rfl
  · cases cmd <;> rfl

abbrev Layer (A N P W : Type) := Exit A N P W ⊕ (Host A N P W).Config

variable [DecidableEq N] (T : Target A N P)
variable [Monad m] (h : Effects.HandlerM m A P W)

def part := partitionStepByTarget (ForspElgot.body rules (forward T h)) inner

def group [Iterate m] : (Host A N P W).Config → m (Layer A N P W) := iter (part T h)

variable [LawfulMonad m]

theorem partEq (c : (Host A N P W).Config) :
    part T h c = match Forsp.dispatch rules c with
      | .transition r => pure (partitionTransfer inner (ForspElgot.classify r))
      | .request p rest => forward T h p c.store >>= fun a =>
          pure (partitionTransfer inner (ForspElgot.classify (Forsp.resume rest c.kont a))) := by
  unfold part partitionStepByTarget ForspElgot.body Forsp.stepM
  cases Forsp.dispatch rules c <;>
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, Function.comp_apply]

variable [Iterate m] [LawfulElgotMonad m]

theorem groupStep (c : (Host A N P W).Config) :
    group T h c = part T h c >>= Sum.elim pure (group T h) :=
  congrFun (LawfulElgotMonad.fixpoint (part T h)) c

/-- Check a prefix up to the first cut or user request. -/
def quiet : Nat → (Host A N P W).Config → Option (Layer A N P W ⊕ (Host A N P W).Config)
  | 0, c => some (.inr c)
  | n + 1, c => match part T (fun _ _ => none) c with
    | some (.inr d) => quiet n d
    | r => r

omit [Iterate m] [LawfulElgotMonad m] in
private theorem transfer {c : (Host A N P W).Config} {r}
    (hr : part T (fun _ _ => none) c = some r) : part T h c = pure r := by
  rw [partEq] at hr ⊢
  cases hd : Forsp.dispatch rules c with
  | transition t => rw [hd] at hr; cases hr; rfl
  | request p rest =>
    rw [hd] at hr
    cases p with
    | enter | force | choose => cases hr; simp only [forward, pure_bind]
    | user p =>
      cases hu : Embedding.unpack c.store.stack with
      | none => simp only [forward, hu, pure_bind] at hr ⊢; cases hr; rfl
      | some s => simp [forward, hu] at hr

theorem advance {n : Nat} {c : (Host A N P W).Config} {r}
    (hr : quiet T n c = some r) : group T h c = Sum.elim pure (group T h) r := by
  induction n generalizing c with
  | zero => cases hr; rfl
  | succ n ih =>
    rw [quiet] at hr
    cases hs : part T (fun _ _ => none) c with
    | none => rw [hs] at hr; cases hr
    | some z =>
      rw [groupStep, transfer T h hs, pure_bind]
      rw [hs] at hr
      cases z with
      | inl => cases hr; rfl
      | inr d => exact ih hr

end Silmaril.Calculi.Forth.ForspBridge.Proofs
