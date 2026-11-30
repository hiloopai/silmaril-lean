module

public import Silmaril.Logic.Halting.Defs
public import Silmaril.Logic.Metatheory.InferenceSystemCat.Fixed
public import Silmaril.Logic.Metatheory.InferenceSystemCat.Properties

@[expose] public section

namespace Silmaril.Logic.Halting

open CategoryTheory Institution Metatheory.InferenceSystemCat

universe u v w m n d

/-- A sentence translation into a specified theory of a target room, with proof objects. -/
structure Theory (P : Type u) (R : Room.{w, m, n}) where
  translate : Sentence P → R.Sen
  axioms : Set R.Sen
  inference : Fixed.{w, d} R.Sen

namespace Theory

variable {P : Type u} {R S : Room.{w, m, n}}

/-- Existence of an object-language proof of the translated sentence. -/
def Provable (T : Theory.{u, w, m, n, d} P R) (φ : Sentence P) : Prop :=
  T.inference.toAmbient.Provable (T.translate φ)

/-- Meaning of both translations at a designated model of the target language. -/
def Represents (T : Theory.{u, w, m, n, d} P R) (M : R.Mod) (C : Computation.{u, v} P) : Prop :=
  ∀ φ, R.Sat M (T.translate φ) ↔ φ.Sat C

/-- Proofs are sound consequences of the stated target axioms. -/
def Sound (T : Theory.{u, w, m, n, d} P R) : Prop :=
  ∀ φ, T.inference.toAmbient.Provable φ → R.Entails T.axioms φ

/-- A certificate translation turns each successful finite execution into a target proof. -/
structure RepresentsWitnesses (T : Theory.{u, w, m, n, d} P R) (C : Computation.{u, v} P) where
  prove : (p : P) → (witness : C.Witness p) → C.accepts p witness →
    T.inference.Derivation (T.translate (.halts p))

/-- A proof in the image fragment of a corridor, with its exact translated conclusion. -/
structure TranslatedProof (T : Theory.{u, w, m, n, d} P R) (c : R ⟶ S) (φ : S.Sen) where
  source : R.Sen
  proof : T.inference.Derivation source
  conclusion : c.sen source = φ

/-- Transport the axioms and proof certificates of a theory through a satisfaction-preserving
corridor. The target proof family recognises the image of the source proof calculus. -/
def map (T : Theory.{u, w, m, n, d} P R) (c : R ⟶ S) : Theory.{u, w, m, n, max w d} P S where
  translate := c.sen ∘ T.translate
  axioms := c.sen '' T.axioms
  inference := ⟨TranslatedProof T c⟩

end Theory
end Silmaril.Logic.Halting
