module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Paths
public import Silmaril.Calculi.Forth.TypedInstitution.Interpretation.Defs
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Open.Coherence

/-! Ordinary monadic evaluation of finite programs and its inclusion in recursive semantics. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

open CategoryTheory
open Typed (Shape)

universe v
variable {T : Type} {X : Signature T} (m : Model X (sig (T := T))) {i o : Shape T}
  {n : Type → Type v} [Monad n] [LawfulMonad n]
  (O : Effects.Support n) (h : Handler m n) (a : Arrow .finite X i o)

/-- The raw action determines the typed state function, even for empty output types. -/
theorem lower_injective {W : Type} {f g : StateT W n (Typed.Stack X.spec o)}
    (eq : ∀ w, Typed.Open.lower f w = Typed.Open.lower g w) : f = g :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.lower_injective eq

/-- Agreement with one raw handler gives coherence for every lawful ordinary monad. -/
theorem encoded_coherent {W : Type} {raw : Effects.HandlerM n X.alphabet.Atom X.alphabet.Op W}
    {g : Typed.Handler X.spec (StateT W n)} (test : X.alphabet.Atom → Bool)
    (agree : Typed.Open.Encodes raw g) : Coherent (X := X) test g :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.encoded_coherent test agree

/-- A structural fold with no iteration. It propagates faults, including the changed store. -/
noncomputable def folded : Set ((raw T).Result m.target) :=
  {io | legal T m.target i io ∧ O.returns
    ((a.map m.names).expansion.execute m.target.system.rules.test h io.1) io.2}

/-- Exact support of pure and bind suffices in the finite fragment. -/
theorem folded_eq (hs : O.spec h = m.target.system.spec) :
    folded m O h a = m.behavior (operational T).finite a := by
  apply Set.ext; rintro ⟨s, r⟩; apply and_congr_right; intro _
  exact ((a.map m.names).expansion.execute_iff (rules := m.target.system.rules) O h s r).trans
    (iff_of_eq (congrArg (fun rel => Effects.Exec _ rel _ r) hs))

theorem folded_iff (hs : O.spec h = m.target.system.spec) (s : Sentence .finite X) :
    s.assertion.Holds (folded m O h) ↔ m.Sat (operational T) s.include := by
  rw [Model.include_sat]
  rcases s with ⟨_, _, p | p⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, folded_eq m O h _ hs] <;> rfl

/-- Take the powerset handler to obtain one ordinary fold for every target. -/
noncomputable def ordinary (T : Type) : Observation .finite (sig (T := T)) where
  Result := (operational T).Result
  behavior d i _ p := {io | legal T d i io ∧ Denotation.support.returns
    (p.expansion.execute d.system.rules.test (Denotation.relational d.system.spec) io.1) io.2}

theorem ordinary_iff (s : Sentence .finite X) :
    m.Sat (ordinary T) s ↔ m.Sat (denotational T) s.include :=
  (folded_iff m Denotation.support (Denotation.relational m.target.system.spec) rfl s).trans
    (satisfaction_iff m s.include)

noncomputable def finiteIso (T : Type) : (ordinary T).rooms ≅ (denotational T).finite.rooms :=
  Observation.comparison _ _ (fun _ m s => (ordinary_iff m s).trans (Model.include_sat _ m s))

noncomputable def ordinaryToGeneral (T : Type) :
    Silmaril.Logic.Institution.Inst.CoHom (ordinary T).institution (denotational T).institution where
  Φ := 𝟭 (Signature T)
  ρ := (finiteIso T).hom ≫ (denotational T).toGeneral.ρ

end Silmaril.Calculi.Forth.TypedInstitution.OpenSystem
