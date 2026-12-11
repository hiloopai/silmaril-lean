module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Policy

/-! # Inverting only the rules for this recursive installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Local
open Elaboration Library.Lists
open Recursion.Source.Written (decl)
variable {r q : Elaboration.Rules} {w v : Elaboration.Frame} {s : Scope} {d : Surface.Decl}
    {p : Publication} {span : Surface.Span} {ts : Surface.Targets} {bs : List Source.Binding}

/-- Both declaration judgments at the actual frames and publication.
No restriction on the expression policy that checked their premises. -/
def Owns (r : Elaboration.Rules) (w : Elaboration.Frame) (s : Scope) (d : Surface.Decl)
    (p : Publication) (v : Elaboration.Frame) : Prop :=
  (r.declaration w s d p v → (Unfoldr.rules r.target).declaration w s d p v ∨
    (Source.policy r.target).declaration w s d p v) ∧
  (∀ cs, r.declarationStep w s d p v cs → Source.Step r.target w s d p v cs)

theorem Owns.source (h : Source.Governed r d.val) : Owns r w s d p v :=
  ⟨fun a => .inr (h.1 _ _ _ _ _ a), h.2 _ _ _ _ _⟩

theorem Owns.global (h : Governed r) : Owns r w s (decl span ts bs) p v :=
  ⟨h.1 _ _ _ _ _ _ _, h.2 _ _ _ _ _ _ _⟩

theorem Owns.union (a : Owns r w s d p v) (b : Owns q w s d p v) (eq : r.target = q.target) :
    Owns (r.union q eq) w s d p v := by
  unfold Owns at b
  rw [← eq] at b
  exact ⟨fun h => h.elim a.1 b.1, fun cs h => h.elim (a.2 cs) (b.2 cs)⟩

/-- Decide only sufficient conditions. A decline leaves other
installation readers free to supply their own contracts. -/
abbrev Selector (r : Elaboration.Rules) :=
  ∀ w s span ts bs p v, Option (PLift (Owns r w s (decl span ts bs) p v))

def Selector.global (h : Governed r) : Selector r := fun _ _ _ _ _ _ _ => some ⟨.global h⟩

def Selector.union (a : Selector r) (b : Selector q) (eq : r.target = q.target) :
    Selector (r.union q eq) := fun w s span ts bs p v => do
  let ⟨l⟩ ← a w s span ts bs p v
  let ⟨h⟩ ← b w s span ts bs p v
  return ⟨l.union h eq⟩

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Local
