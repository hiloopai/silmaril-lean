module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Finite

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution

variable {T : Type} {X : Signature T} {W : Type} {o : Typed.Shape T}

private theorem injective {f g : StateT W Option (Typed.Stack X.spec o)}
    (eq : ∀ w, Typed.Open.lower f w = Typed.Open.lower g w) : f = g := by
  funext w
  have h := eq w
  unfold Typed.Open.lower StateT.run at h
  cases lf : f w <;> cases rg : g w <;> rw [lf, rg] at h
  · cases h
  · cases h
  · obtain ⟨hx, hw⟩ := Effects.Store.mk.inj (Effects.Reply.ok.inj (Option.some.inj h))
    exact congrArg some (Prod.ext (Subtype.ext hx) hw)

theorem option_coherent {h : Effects.HandlerM Option X.alphabet.Atom X.alphabet.Op W}
    {g : Typed.Handler X.spec (StateT W Option)} (test : X.alphabet.Atom → Bool)
    (agree : Typed.Open.Encodes h g) : Coherent (X := X) test g := by
  intro _ _ _ p q; funext xs
  apply injective
  intro w
  rw [← p.execute_lower test agree, ← q.execute_lower test agree, p.execute_unique q test h]

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem
