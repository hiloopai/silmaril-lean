module

public import Silmaril.Calculi.ForspElgot.Defs
public import Silmaril.Calculi.ForspMetaTree.Defs
public import Silmaril.Semantics.Elgot.Partition.Thms

/-! # Group transitions up to a call of the dispatch thunk or a final return -/

@[expose] public section
namespace Silmaril.Calculi.ForspMetaTree.Proofs
open Forsp ForspMeta Elgot
open ForspElgot (classify body)

universe v
variable {S D P W : Type} {m : Type → Type v}

/-- A handled layer, with local transitions reduced before binding. -/
theorem body_eq [Monad m] [LawfulMonad m] [DecidableEq S] (g : Rules S W) (h : GuestHandler m S D P W)
    (c : ListConfig S D P W) :
    body g h c = match dispatch g c with
      | .transition r => pure (classify r)
      | .request p rest => h p c.store >>= fun a => pure (classify (resume rest c.kont a)) := by
  unfold body stepM
  cases dispatch g c <;> simp only [bind_assoc, pure_bind, Function.comp_apply]

/-- Administrative code has label zero. The loop's initial pair alone
has label one. Guest code is opaque to this test. -/
def inner (c : HostConfig S D P W) : Bool :=
  match c.ctrl with
  | .code (.pair _ _ 1) => false
  | _ => true

abbrev Target (S D P W : Type) := HostOutcome S D P W ⊕ HostConfig S D P W

variable [DecidableEq S] (g : Rules S W) [Monad m] (h : GuestHandler m S D P W)

def part := partitionStepByTarget (body rules (forward g h)) inner

def group [Iterate m] : HostConfig S D P W → m (Target S D P W) := iter (part g h)

/-- Certificate for a finite sequence of silent steps. An invocation
blocks the check. Crossing the loop head ends it. -/
def quiet : Nat → HostConfig S D P W → Option (Target S D P W ⊕ HostConfig S D P W)
  | 0, c => some (.inr c)
  | n + 1, c => match part g (fun _ _ => none) c with
    | some (.inr d) => quiet n d
    | r => r

variable [LawfulMonad m]

theorem quietStep (c : HostConfig S D P W) {r}
    (hq : part g (fun _ _ => none) c = some r) : part g h c = pure r := by
  simp only [part, partitionStepByTarget, body_eq] at *
  cases hd : dispatch rules c with
  | transition x =>
    rw [hd] at hq
    cases hq
    simp only [map_pure]
  | request op rest =>
    rw [hd] at hq
    cases hv : invocation op c.store.stack with
    | none =>
      simp only [forward, hv, pure_bind, map_pure] at *
      cases hq
      rfl
    | some req =>
      obtain ⟨p, s, tail⟩ := req
      simp [forward, hv] at hq

variable [Iterate m] [LawfulElgotMonad m]

theorem groupStep (c : HostConfig S D P W) :
    group g h c = part g h c >>= Sum.elim pure (group g h) :=
  congrFun (LawfulElgotMonad.fixpoint (part g h)) c

theorem advance {n : Nat} {c : HostConfig S D P W} {r}
    (hq : quiet g n c = some r) : group g h c = Sum.elim pure (group g h) r := by
  induction n generalizing c with
  | zero => cases hq; rfl
  | succ n ih =>
    rw [quiet] at hq
    cases hs : part g (fun _ _ => none) c with
    | none => rw [hs] at hq; cases hq
    | some z =>
      rw [groupStep, quietStep g h c hs, pure_bind]
      rw [hs] at hq
      cases z with
      | inl => cases hq; rfl
      | inr d => exact ih hq

end Silmaril.Calculi.ForspMetaTree.Proofs
