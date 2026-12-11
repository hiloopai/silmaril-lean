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

open Namespace in
theorem overlay_type {incoming path entry} (base : Namespace)
    (h : incoming.typeBindingAt path = some entry) : (base.overlay incoming).typeBindingAt path = some entry := by
  cases path with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [typeBindingAt] at *
      change (incoming.symbols.typeBindings ++ _).lookup x = _
      simp [List.lookup_append, h]
    | cons y ys =>
      simp only [typeBindingAt] at *
      cases hm : incoming.modules.lookup x with
      | none => simp [hm] at h
      | some m =>
        change ((incoming.modules ++ base.modules).lookup x).bind _ = _
        simpa [List.lookup_append, hm] using h

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
