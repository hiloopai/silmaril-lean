module

public import Silmaril.SSA.CASMany.Run.Thms

/-! A raw fork prefix witnessing nonempty populations of every size. -/

@[expose] public section
namespace SSA.CASMany

/-- Main creates `n` children, then runs the same increment. Each
child also ends at its return node. This raw tree needs no join to
observe main once all workers have ended. -/
noncomputable def spawn {A : Type} (l : A) : ℕ → Code A
  | 0 => loop l (.num 0)
  | n + 1 => Tree.node ⟨.inr .fork, .unit⟩
      (Sum.elim (fun _ => spawn l n) (fun _ => loop l (.num 0)))

end SSA.CASMany
