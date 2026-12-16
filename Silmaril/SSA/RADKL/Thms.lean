module

public import Silmaril.SSA.RADKL.Defs
import Silmaril.Proofs.SSA.RADKL.Context

/-! New read-only comparison for Neel Krishnaswami's *ssa-v2*, §9.5.
See [the guide](../../../docs/projects/compilers/ssa-v2/comparisons/ra-dkl.md). -/

@[expose] public section

namespace SSA.RADKL

variable {n : ℕ} {V X Y : Type} {μ : Mem n V} {a b w : View n}
  {xs : List (Mem n V)} {p q : Code n V X} {r : X}

/-- The decision tree for a primitive read gives its closed denotation. -/
theorem denote_load (i : Fin n) : denote (Code.load (V := V) i) = read i :=
  Proofs.denote_load i

/-- Substituting decision trees computes closed monadic bind. -/
theorem denote_bind (p : Code n V X) (f : X → Code n V Y) :
    denote (p.bind f) = seq (denote p) (fun x => denote (f x)) :=
  Proofs.denote_bind p f

/-- Exact execution produces a closed trace with one transition. -/
theorem sound (ev : Eval μ p a b r) (hm : ValidMem μ) (ha : Down μ a) :
    denote p a [μ] b r := Proofs.sound ev hm ha

/-- Characterization including interruptions. The environment may add messages
at *any* location. Run at the closing memory and allow a larger final view. -/
theorem trace_iff : denote p a (xs ++ [μ]) w r ↔
    Valid a (xs ++ [μ]) w ∧ ∃ b, Eval μ p a b r ∧ b ≤ w := Proofs.trace_iff

/-- The exact state-based test for closed trace inclusion. -/
theorem included_iff : Included p q ↔
    ∀ μ a b r, ValidMem μ → Down μ a → Eval μ p a b r → ∃ c, Eval μ q a c r ∧ c ≤ b :=
  Proofs.included_iff

/-- Directional adequacy for returned values in the read-only language. -/
theorem Included.adequate (inc : Included p q) (hm : ValidMem μ) (ha : Down μ a)
    (ev : Eval μ p a b r) : ∃ c, Eval μ q a c r :=
  (included_iff.mp inc μ a b r hm ha ev).imp fun _ h => h.1

/-- Prefixes, suffixes and branching contexts can use this order. -/
theorem Included.bind {f g : X → Code n V Y} (pq : Included p q)
    (fg : ∀ x, Included (f x) (g x)) : Included (p.bind f) (q.bind g) :=
  Proofs.bind_included pq fg

/-- Both introduction and elimination preserve the denotation. -/
theorem unused (i : Fin n) (p : Code n V X) :
    Included (.ask i fun _ => p) p ∧ Included p (.ask i fun _ => p) :=
  Proofs.unused i p

end SSA.RADKL
