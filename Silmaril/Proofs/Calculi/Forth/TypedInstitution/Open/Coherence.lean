module

public import Silmaril.Calculi.Forth.TypedInstitution.Interpretation.Defs
public import Silmaril.Calculi.Forth.Typed.Interpretation.Thms

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution

universe v
variable {T : Type} {X : Signature T} {W : Type} {o : Typed.Shape T}
  {m : Type → Type v} [Monad m] [LawfulMonad m]

-- Reconstruct the typed result by binding a decoder. The starting action
-- supplies a fallback even if there is no stack of the target shape.
theorem lower_injective {f g : StateT W m (Typed.Stack X.spec o)}
    (eq : ∀ w, Typed.Open.lower f w = Typed.Open.lower g w) : f = g := by
  classical
  funext w
  let decode : Effects.Reply X.alphabet.Atom W → m (Typed.Stack X.spec o × W)
    | .ok s => if h : Typed.Fits X.spec o s.stack then pure (⟨s.stack, h⟩, s.world) else f.run w
    | .error _ _ => f.run w
  have inv (x : Typed.Stack X.spec o × W) : decode (.ok ⟨x.1.val, x.2⟩) = pure x := by
    simp [decode, x.1.property]
  have hh := congrArg (fun z => z >>= decode) (eq w)
  simpa [Typed.Open.lower, bind_assoc, inv, StateT.run] using hh

theorem encoded_coherent {h : Effects.HandlerM m X.alphabet.Atom X.alphabet.Op W}
    {g : Typed.Handler X.spec (StateT W m)} (test : X.alphabet.Atom → Bool)
    (agree : Typed.Open.Encodes h g) : Coherent (X := X) test g := by
  intro _ _ _ p q; funext xs
  apply lower_injective
  intro w
  rw [← p.execute_lower test agree, ← q.execute_lower test agree, p.execute_unique q test h]

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem
