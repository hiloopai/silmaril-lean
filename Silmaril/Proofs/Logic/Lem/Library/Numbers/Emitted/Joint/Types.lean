module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Types

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs

public theorem types {a b} (s : Shape a) (t : Shape b) (h : s.ty = t.ty) :
    (⟨a,s⟩ : Σ c, Shape c) = ⟨b,t⟩ := by
  induction s generalizing b with
  | arr x y hx hy =>
    cases t <;> try {cases h}
    next u v =>
      obtain ⟨h₁,h₂⟩ := HOL4.Fam.arr.inj h
      cases hx u h₁; cases hy v h₂; rfl
  | _ => cases t <;> first | rfl | cases h | exact absurd h (by decide)

private theorem shapes {a b} (s : Shape a) (t : Shape b) (h : a = b) :
    (⟨a,s⟩ : Σ c, Shape c) = ⟨b,t⟩ := by
  induction s generalizing b with
  | arr x y hx hy =>
    cases t <;> try {cases h}
    next u v =>
      obtain ⟨h₁,h₂⟩ := Core.Ty.arr.inj h
      cases hx u h₁; cases hy v h₂; rfl
  | _ => cases t <;> first | rfl | cases h | exact absurd h (by decide)

public theorem same {a} (s t : Shape a) : s = t := by
  exact eq_of_heq (Sigma.mk.inj (shapes s t rfl)).2

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
