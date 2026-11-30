module

public import Silmaril.Logic.Halting.Theory.Connectives.Defs
public import Silmaril.Logic.Halting.Theory.Thms

@[expose] public section

namespace Silmaril.Logic.Halting.Theory.Connectives

open Institution Metatheory.InferenceSystemCat

universe u v w m n d

variable {P : Type u} {R : Room.{w, m, n}} {T : Theory.{u, w, m, n, d} P R}
  {C : Computation.{u, v} P}

/-- The two positive translations combined by object-language conjunction. -/
def haltsAnd (K : T.Connectives) (p q : P) : R.Sen := K.conj (T.translate (.halts p)) (T.translate (.halts q))

/-- The two positive translations combined by object-language disjunction. -/
def haltsOr (K : T.Connectives) (p q : P) : R.Sen := K.disj (T.translate (.halts p)) (T.translate (.halts q))

theorem provable_haltsAnd (K : T.Connectives) (witnesses : T.RepresentsWitnesses C) {p q : P}
    (hp : C.Halts p) (hq : C.Halts q) : T.inference.toAmbient.Provable (K.haltsAnd p q) := by
  obtain ⟨dp⟩ := witnesses.provable_halts hp
  obtain ⟨dq⟩ := witnesses.provable_halts hq
  exact ⟨K.conjIntro dp dq⟩

theorem provable_haltsOr (K : T.Connectives) (witnesses : T.RepresentsWitnesses C) {p q : P}
    (h : C.Halts p ∨ C.Halts q) : T.inference.toAmbient.Provable (K.haltsOr p q) := by
  rcases h with hp | hq
  · exact (witnesses.provable_halts hp).elim fun dp => ⟨K.disjIntroLeft dp⟩
  · exact (witnesses.provable_halts hq).elim fun dq => ⟨K.disjIntroRight dq⟩

/-- Positive conjunctive theoremhood under witness representation and sound interpretation. -/
theorem provable_haltsAnd_iff (K : T.Connectives) (witnesses : T.RepresentsWitnesses C)
    {M : R.Mod} (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C)
    (p q : P) : T.inference.toAmbient.Provable (K.haltsAnd p q) ↔ C.Halts p ∧ C.Halts q :=
  ⟨fun h => ((K.sat_conj M _ _).trans ((represents _).and (represents _))).mp (sound _ h M models),
    fun h => K.provable_haltsAnd witnesses h.1 h.2⟩

/-- Disjunction reflects to truth of a branch in the designated computation. -/
theorem provable_haltsOr_iff (K : T.Connectives) (witnesses : T.RepresentsWitnesses C)
    {M : R.Mod} (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C)
    (p q : P) : T.inference.toAmbient.Provable (K.haltsOr p q) ↔ C.Halts p ∨ C.Halts q :=
  ⟨fun h => ((K.sat_disj M _ _).trans ((represents _).or (represents _))).mp (sound _ h M models),
    K.provable_haltsOr witnesses⟩

end Silmaril.Logic.Halting.Theory.Connectives
