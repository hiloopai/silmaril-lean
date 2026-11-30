module

public import Silmaril.Logic.Halting.Theory.Connectives.Encoding.Defs
public import Silmaril.Logic.Halting.Theory.Connectives.Thms

@[expose] public section

namespace Silmaril.Logic.Halting.Theory

open Institution Metatheory.InferenceSystemCat

universe u v w m n d

variable {P : Type u} {R : Room.{w, m, n}} {T : Theory.{u, w, m, n, d} P R}
  {C : Computation.{u, v} P}

theorem ProofTransfer.provable {a b : R.Sen} (transfer : T.ProofTransfer a b)
    (h : T.inference.toAmbient.Provable a) : T.inference.toAmbient.Provable b :=
  h.elim fun proof => ⟨transfer proof⟩

namespace Connectives

variable (K : T.Connectives) {p q encoded : P}

/-- From an encoded AND proof, project the two branch proofs using the outward bridge. -/
theorem branches_of_provable_encodedAnd (eliminate : K.ConjunctionElimination)
    (toConjunction : T.ProofTransfer (T.translate (.halts encoded)) (K.haltsAnd p q))
    (proof : T.Provable (.halts encoded)) : T.Provable (.halts p) ∧ T.Provable (.halts q) :=
  let compound := toConjunction.provable proof
  ⟨eliminate.left.provable compound, eliminate.right.provable compound⟩

/-- Combine two branch proofs and use the inward bridge to prove encoded AND. -/
theorem provable_encodedAnd_of_branches
    (fromConjunction : T.ProofTransfer (K.haltsAnd p q) (T.translate (.halts encoded)))
    (proofs : T.Provable (.halts p) ∧ T.Provable (.halts q)) : T.Provable (.halts encoded) := by
  obtain ⟨⟨left⟩, ⟨right⟩⟩ := proofs
  exact ⟨fromConjunction (K.conjIntro left right)⟩

/-- A two-way proof bridge and conjunction rules characterize encoded AND theoremhood. -/
theorem provable_encodedAnd_iff (eliminate : K.ConjunctionElimination)
    (toConjunction : T.ProofTransfer (T.translate (.halts encoded)) (K.haltsAnd p q))
    (fromConjunction : T.ProofTransfer (K.haltsAnd p q) (T.translate (.halts encoded))) :
    T.Provable (.halts encoded) ↔ T.Provable (.halts p) ∧ T.Provable (.halts q) :=
  ⟨K.branches_of_provable_encodedAnd eliminate toConjunction,
    K.provable_encodedAnd_of_branches fromConjunction⟩

/-- Either branch proof is sufficient for encoded OR. -/
theorem provable_encodedOr_of_branch
    (fromDisjunction : T.ProofTransfer (K.haltsOr p q) (T.translate (.halts encoded)))
    (h : T.Provable (.halts p) ∨ T.Provable (.halts q)) : T.Provable (.halts encoded) := by
  rcases h with left | right
  · exact left.elim fun proof => ⟨fromDisjunction (K.disjIntroLeft proof)⟩
  · exact right.elim fun proof => ⟨fromDisjunction (K.disjIntroRight proof)⟩

/-- For a bidirectional bridge, reflection of encoded OR to theoremhood of a branch is
exactly the disjunction property at the pair of translated branch sentences. -/
theorem encodedOr_reflection_iff_disjunctionPropertyAt
    (toDisjunction : T.ProofTransfer (T.translate (.halts encoded)) (K.haltsOr p q))
    (fromDisjunction : T.ProofTransfer (K.haltsOr p q) (T.translate (.halts encoded))) :
    (T.Provable (.halts encoded) → T.Provable (.halts p) ∨ T.Provable (.halts q)) ↔
      K.DisjunctionPropertyAt (T.translate (.halts p)) (T.translate (.halts q)) :=
  ⟨fun reflect h => reflect (fromDisjunction.provable h),
    fun property h => property (toDisjunction.provable h)⟩

/-- Soundness in the representing model yields operational halting of some branch. -/
theorem halts_or_of_provable_haltsOr {M : R.Mod}
    (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C)
    (proof : T.inference.toAmbient.Provable (K.haltsOr p q)) : C.Halts p ∨ C.Halts q :=
  ((K.sat_disj M _ _).trans ((represents (.halts p)).or (represents (.halts q)))).mp
    (sound _ proof M models)

/-- The outward bridge and soundness yield branch truth from an encoded OR proof. -/
theorem halts_or_of_provable_encodedOr {M : R.Mod}
    (toDisjunction : T.ProofTransfer (T.translate (.halts encoded)) (K.haltsOr p q))
    (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C)
    (proof : T.Provable (.halts encoded)) : C.Halts p ∨ C.Halts q :=
  K.halts_or_of_provable_haltsOr sound models represents (toDisjunction.provable proof)

/-- Reflection to branch proof needs completeness only for these two positive translations. -/
theorem disjunctionPropertyAt_of_branch_completeness {M : R.Mod}
    (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C)
    (leftComplete : C.Halts p → T.Provable (.halts p))
    (rightComplete : C.Halts q → T.Provable (.halts q)) :
    K.DisjunctionPropertyAt (T.translate (.halts p)) (T.translate (.halts q)) :=
  fun h => (K.halts_or_of_provable_haltsOr sound models represents h).imp leftComplete rightComplete

/-- A theory's finite-witness translation establishes the local property for its positive formulas. -/
theorem disjunctionPropertyAt_of_witnesses {M : R.Mod}
    (sound : T.Sound) (models : M ∈ R.modelsOf T.axioms) (represents : T.Represents M C)
    (witnesses : T.RepresentsWitnesses C) :
    K.DisjunctionPropertyAt (T.translate (.halts p)) (T.translate (.halts q)) :=
  K.disjunctionPropertyAt_of_branch_completeness sound models represents
    witnesses.provable_halts witnesses.provable_halts

/-- An outward bridge reflects encoded OR to branch theoremhood when the local disjunction
property has been established. -/
theorem branch_of_provable_encodedOr
    (toDisjunction : T.ProofTransfer (T.translate (.halts encoded)) (K.haltsOr p q))
    (property : K.DisjunctionPropertyAt (T.translate (.halts p)) (T.translate (.halts q)))
    (proof : T.Provable (.halts encoded)) : T.Provable (.halts p) ∨ T.Provable (.halts q) :=
  property (toDisjunction.provable proof)

/-- With the local property, the two proof bridge directions give the encoded OR equivalence. -/
theorem provable_encodedOr_iff
    (toDisjunction : T.ProofTransfer (T.translate (.halts encoded)) (K.haltsOr p q))
    (fromDisjunction : T.ProofTransfer (K.haltsOr p q) (T.translate (.halts encoded)))
    (property : K.DisjunctionPropertyAt (T.translate (.halts p)) (T.translate (.halts q))) :
    T.Provable (.halts encoded) ↔ T.Provable (.halts p) ∨ T.Provable (.halts q) :=
  ⟨K.branch_of_provable_encodedOr toDisjunction property, K.provable_encodedOr_of_branch fromDisjunction⟩

end Connectives
end Silmaril.Logic.Halting.Theory
