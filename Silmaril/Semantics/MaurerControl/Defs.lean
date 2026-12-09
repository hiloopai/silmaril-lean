module

public import Silmaril.Semantics.MaurerWP.Partial.Defs

/-! Finite Boolean control over a partial Maurer machine. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerControl

open MaurerUB
universe u j
variable {α σ : Type u} {ι : Type j}

/-- The two continuations are `next false` and `next true`. -/
inductive Tree (α : Type u) where
  | done
  | action (a : α) (next : Bool → Tree α)

/-- A straight-line program ignores replies when choosing its continuation. -/
def Tree.ofWord : List α → Tree α
  | [] => .done
  | a :: w => .action a (fun _ => ofWord w)

structure Outcome (α σ : Type u) where
  word : List α
  replies : List Bool
  state : σ

def Outcome.cons (a : α) (b : Bool) (r : Outcome α σ) : Outcome α σ :=
  ⟨a :: r.word, b :: r.replies, r.state⟩

/-- Read the named cell in the post-state. UB anywhere on the chosen path
discards the entire observation. -/
noncomputable def eval (H : Machine.{u}) : Tree H.A → H.State → Option (Outcome H.A H.State)
  | .done, s => some ⟨[], [], s⟩
  | .action a next, s => (H.step a s).bind fun t =>
      let b := H.read a t
      (eval H (next b) t).map (Outcome.cons a b)

structure Request (α σ : Type u) where
  tree : Tree α
  start : σ
  post : Outcome α σ → Prop

/-- Each required execution must succeed, even for a trivial postcondition. -/
def Satisfies (H : Machine.{u}) (d : ι → Request H.A H.State) : Prop :=
  ∀ i, ∃ r, eval H (d i).tree (d i).start = some r ∧ (d i).post r

/-- Require only definedness on the unique successful reference words.
Below the reference this forces the entire outcome, including the replies. -/
noncomputable def paths (H : Machine.{u}) (d : ι → Request H.A H.State)
    (sat : Satisfies H d) : ι → MaurerWP.Request H.A H.State :=
  fun i => ⟨(sat i).choose.word, (d i).start, fun _ => True⟩

end Silmaril.Semantics.MaurerControl
