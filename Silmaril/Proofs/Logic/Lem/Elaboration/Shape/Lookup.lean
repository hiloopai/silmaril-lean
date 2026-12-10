module

public import Silmaril.Logic.Lem.Elaboration.Shape.Result

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape.Proofs

theorem at_iff (b : Binding) (s : Core.Scheme) (x : Scheme s) :
    b.at? s = some x ↔ b = ⟨s, x⟩ := by
  rcases b with ⟨⟨n, a⟩, y⟩
  rcases s with ⟨m, c⟩
  by_cases h : n = m
  · subst m
    by_cases e : a = c
    · subst c; simp [Binding.at?]
    · simp [Binding.at?, e]
  · simp [Binding.at?, h]

theorem key_iff (ns : Namespace) (k : Key) (s : Core.Scheme) (x : Scheme s) :
    ns.schemeKey k s = some x ↔ ns.schemeSlot k = some (some ⟨s, x⟩) := by
  unfold Namespace.schemeKey Namespace.schemeBinding
  cases ns.schemeSlot k with
  | none => simp
  | some v => cases v <;> simp [at_iff]

theorem specified (s : Scope) (x : String) (a : Option String) (sig : Signature)
    (t : Option Surface.Ty) (b : Option Binding) :
    (s.specify x a sig t b).promisedKey x = b := by
  cases b <;> simp [Scope.promisedKey, Scope.specify]
  exact fun _ _ _ h => Ne.symm h

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
