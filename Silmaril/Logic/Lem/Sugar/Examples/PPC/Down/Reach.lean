module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Thms

/-! # The direction and budget of PPC downward reachability -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
open Library.Collections.Sets.Iteration

variable {α : Type} (R : Set (α × α))

def endpoints := Prod.fst '' R ∪ Prod.snd '' R

def predecessors : Set α →o Set α where
  toFun s := {y | ∃ z ∈ s, (y,z) ∈ R}
  monotone' _ _ h _ := fun ⟨z, hz, edge⟩ => ⟨z, h hz, edge⟩

def reaches (y x : α) := Relation.ReflTransGen (fun u v => (u,v) ∈ R) y x

/-- Each edge points toward zero. No natural budget reaches the entire chain. -/
def chain : Set (Nat × Nat) := {p | p.1 = p.2 + 1}

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
