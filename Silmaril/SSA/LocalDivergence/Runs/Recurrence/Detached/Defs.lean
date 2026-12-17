module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Defs

/-!
# A detached child with no last turn

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.Detached

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open SplitJoin (Owned emptyPost)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

/-- Either ready to fork, or remembering a value after detachment. -/
abbrev State (X : Type) := Unit ⊕ X

def invariant (X : Type) : Set (State X × Owned) := {z | z.2 = emp}

/-- A genuine heap instruction, discarding both possible replies. -/
def tick {X} (c : (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inl (.inl .flip), PUnit.unit⟩ (fun _ => c)

def lap (X : Type) (_ : Unit) : (thr ℕ).Tr (X ⊕ Unit) := tick (Tree.ret (.inr ()))

def spin (X : Type) : (thr ℕ).Tr X := Tree.dagger (lap X) ()

/-- The child keeps running. The parent detaches before the backedge. -/
def launch {X : Type} (k : ℕ → (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inr .fork, (emptyPost, emptyPost)⟩
    (Sum.elim (fun i => Tree.node ⟨.inr .detach, i⟩ (fun _ => k i)) (fun _ => spin X))

def body {X : Type} (remember : ℕ → X) : State X → (thr ℕ).Tr (Unit ⊕ State X)
  | .inl _ => launch (fun i => Tree.ret (.inr (.inr (remember i))))
  | .inr x => tick (Tree.ret (.inr (.inr x)))

def erase : State ℕ → State Unit
  | .inl _ => .inl ()
  | .inr _ => .inr ()

abbrev source := body id
abbrev target := body (fun _ => ())

/-- A mark replaces the observer's single register with a fresh
name. The reservation grows on every mark. -/
abbrev meter : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit where
  Q := ℕ
  part _ := emp
  move _ B N l b q := B = {q} ∧ N = B ∧ l = .quiet ∧ b = true

abbrev system := sys (model ℕ).Mt (thr ℕ).sem meter

abbrev Config := Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml Unit

def initial : Config :=
  Cfg.one Tbl.nil 0 (Tree.dagger target (.inl ())) emp none

/-- An internal step at this actor, making no names and preserving
the configuration. Record the exact reservation of the successor. -/
def Turn (σ : Config) (t : ℕ) (D V : Finset ℕ) : Prop :=
  ∃ z N, FitsAt (thr ℕ).sem σ emp z ∧ Step (model ℕ).Mt (thr ℕ).sem σ emp t ∅ N σ ∧
    V = D ∪ N ∪ supp z.1

end
end SSA.Designated.SC.Std.Detached
