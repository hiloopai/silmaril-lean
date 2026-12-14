module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Finite
public import Silmaril.Calculi.Forth.TypedInstitution.Premonoidal.Thms
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Open.Coherence

/-! Operational observations of stateful premonoidal interpretations. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

open Premonoidal.Concrete
open Typed (Shape Stack)

variable {T : Type} {X : Signature T} (m : Model X (sig (T := T))) {i o : Shape T}
  {n : Type → Type} [Monad n] [LawfulMonad n] (O : Effects.Support n)
  (g : Prefix m.target.typing (StateT m.target.system.World n))
  (ok : Coherent (X := m.target.sig) m.target.system.rules.test (handler g))

/-- Observe the stateful categorical arrow through possible replies. Lowering
retains the world and erases only the proof that the returned stack fits. -/
noncomputable def prefixGraph (a : Arrow .finite X i o) : Set ((raw T).Result m.target) :=
  {io | ∃ hs : legal T m.target i io, O.returns
    (Typed.Open.lower (((Categorical.prefixModel _ g ok).eval (a.map m.names)).of
      (⟨io.1.stack, hs.1⟩ : Stack m.target.typing i)) io.1.world) io.2}

variable (h : Handler m n) (agree : Typed.Open.Encodes h (handler g))

include agree in
theorem prefix_lower (a : Arrow .finite X i o) (x : Stack m.target.typing i) (w : m.target.system.World) :
    Typed.Open.lower (((Categorical.prefixModel _ g ok).eval (a.map m.names)).of x) w =
      (a.map m.names).expansion.execute m.target.system.rules.test h ⟨x.val, w⟩ :=
  (congrArg (Typed.Open.lower · w) (Categorical.agrees _ g ok (a.map m.names) x)).trans
    ((a.map m.names).expansion.execute_lower _ agree x w).symm

include agree in
theorem prefix_eq_folded (a : Arrow .finite X i o) :
    prefixGraph m O g ok a = folded m O h a := by
  apply Set.ext; rintro ⟨⟨xs, w⟩, r⟩
  have eq (hx : Typed.Fits m.target.typing i xs) := prefix_lower m g ok h agree a ⟨xs, hx⟩ w
  exact ⟨fun ⟨hs, ret⟩ => ⟨hs, eq hs.1 ▸ ret⟩, fun ⟨hs, ret⟩ => ⟨hs, (eq hs.1).symm ▸ ret⟩⟩

include agree in
theorem prefix_iff (hs : O.spec h = m.target.system.spec) (s : Sentence .finite X) :
    s.assertion.Holds (prefixGraph m O g ok) ↔ m.Sat (denotational T) s.include := by
  rw [funext (prefix_eq_folded m O g ok h agree)]
  exact (folded_iff m O h hs s).trans (satisfaction_iff m s.include)

/-- For partial state functions the raw action determines the typed
action, so primitive agreement already implies coherence. -/
theorem option_coherent {W : Type} {h : Effects.HandlerM Option X.alphabet.Atom X.alphabet.Op W}
    {g : Typed.Handler X.spec (StateT W Option)} (test : X.alphabet.Atom → Bool)
    (agree : Typed.Open.Encodes h g) : Coherent (X := X) test g :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.option_coherent test agree

end Silmaril.Calculi.Forth.TypedInstitution.OpenSystem
