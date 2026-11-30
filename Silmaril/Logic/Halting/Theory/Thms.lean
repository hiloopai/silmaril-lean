module

public import Silmaril.Logic.Halting.Theory.Defs
public import Silmaril.Logic.Halting.Thms

@[expose] public section

namespace Silmaril.Logic.Halting.Theory

open CategoryTheory Institution

universe u v w m n d

variable {P : Type u} {R S : Room.{w, m, n}} {T : Theory.{u, w, m, n, d} P R}
  {C : Computation.{u, v} P}

/-- Any actual finite execution yields provable halting when execution certificates translate. -/
theorem RepresentsWitnesses.provable_halts (h : T.RepresentsWitnesses C) {p : P}
    (run : C.Halts p) : T.Provable (.halts p) := by
  obtain ⟨witness, accepts⟩ := run
  exact ⟨h.prove p witness accepts⟩

/-- To reflect a proof to an intended computation, the designated model must represent that
computation and satisfy the axioms of the theory. -/
theorem Sound.sat_of_provable {M : R.Mod} (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms)
    (represents : T.Represents M C) {φ : Sentence P} (proof : T.Provable φ) : φ.Sat C :=
  (represents φ).mp (sound _ proof M models)

theorem Sound.halts_of_provable {M : R.Mod} (sound : T.Sound)
    (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C) {p : P}
    (proof : T.Provable (.halts p)) : C.Halts p := sound.sat_of_provable models represents proof

theorem Sound.nonhalts_of_provable {M : R.Mod} (sound : T.Sound)
    (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C) {p : P}
    (proof : T.Provable (.nonhalts p)) : ¬ C.Halts p := sound.sat_of_provable models represents proof

/-- Positive theoremhood characterizes operational halting when both independent directions hold. -/
theorem provable_halts_iff {M : R.Mod} (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms)
    (represents : T.Represents M C) (witnesses : T.RepresentsWitnesses C) (p : P) :
    T.Provable (.halts p) ↔ C.Halts p :=
  ⟨sound.halts_of_provable models represents, witnesses.provable_halts⟩

theorem Sound.map (sound : T.Sound) (c : R ⟶ S) : (T.map c).Sound := by
  rintro _ ⟨⟨source, proof, rfl⟩⟩
  exact c.entails_map (sound source ⟨proof⟩)

theorem Represents.map {c : R ⟶ S} {M : S.Mod} (h : T.Represents (c.mod.obj M) C) :
    (T.map c).Represents M C := fun φ => (c.sat M (T.translate φ)).trans (h φ)

/-- Witness-derived proofs can be checked in the image proof calculus of the target room. -/
def RepresentsWitnesses.map (h : T.RepresentsWitnesses C) (c : R ⟶ S) :
    (T.map c).RepresentsWitnesses C where
  prove p witness accepts := ⟨_, h.prove p witness accepts, rfl⟩

end Silmaril.Logic.Halting.Theory
