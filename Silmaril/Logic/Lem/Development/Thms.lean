module

public import Silmaril.Logic.Lem.Development.Defs
import Silmaril.Proofs.Logic.Lem.Development.Admission

/-! # Admission, expansion and borrowing at a defined environment -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core Institution

variable {F G : Fragment} {S T : Signature}

theorem Embedding.satisfaction (f : Embedding S T) (N : T.Model) (p : Sentence S.frag) :
    (p.map f.hom).holds N.val ↔ p.holds (f.reduct N).val :=
  p.holds_map _ _

/-- The canonical family retains its scheme and every admissible
numeric assignment, including assignments with the same erased type. -/
theorem Embedding.family_value (f : Embedding S T) {k : Elaboration.Key} {a : Numeric.Family S.frag}
    (h : S.world.familyAt k = some a) (N : T.Model) :
    T.world.familyAt k = some (a.map f.hom) ∧
      ∀ (ν : Numeric.Assignment a.lengths) (ok : Numeric.Satisfies a.scheme.ranges ν)
        (δ : TyEnv a.arity),
        N.val.terms _ ((a.map f.hom).symbol ν ok) δ = (f.reduct N).val.terms _ (a.symbol ν ok) δ :=
  ⟨f.families k a h, fun _ _ _ => rfl⟩

/-- Use a table expansion theorem directly, without choosing representatives. -/
theorem Embedding.bijective_of_unique (f : Embedding S T)
    (h : ∀ M ∈ S.contract.admitted, ∃! N ∈ T.contract.admitted, N.reduct f.hom = M) :
    Function.Bijective f.reduct := by
  refine (Function.bijective_iff_existsUnique _).mpr fun M => ?_
  obtain ⟨N, ⟨valid, eq⟩, uniq⟩ := h M.val M.property
  exact ⟨⟨N, valid⟩, Subtype.ext eq, fun K hk => Subtype.ext (uniq K.val ⟨K.property, congrArg Subtype.val hk⟩)⟩

theorem Embedding.conservative (f : Embedding S T) (expand : Function.Surjective f.reduct)
    (ps : Set (Sentence S.frag)) (q : Sentence S.frag) :
    (plain.room S).Entails ps q ↔ (plain.room T).Entails (Sentence.map f.hom '' ps) (q.map f.hom) :=
  (plain.corridor f).entails_map_iff expand ps q

/-- A single witness refutes universal falsehood. -/
theorem consistent (S : Signature) (witness : S.Model) :
    ¬ (plain.room S).Entails ∅ (Term.bool (Γ := (Fin.elim0 : Ctx 0 0)) false).close :=
  fun h => Bool.false_ne_true (h witness (fun _ hp => hp.elim) Fin.elim0 (fun i => i.elim0))

/-- A syntactic assertion is a particular predicate in the existing admission room. -/
def predicate (p : Sentence F) : Admission.Predicate (Interpretation F) := {M | p.holds M}

theorem admission_iff (S : Signature) (ps : Set (Sentence S.frag)) (q : Sentence S.frag) :
    (plain.room S).Entails ps q ↔
      (Admission.room S.contract.admitted).Entails (predicate '' ps) (predicate q) :=
  ⟨fun h N hp => h N.as (fun p he => hp _ ⟨p, he, rfl⟩),
   fun h M hp => h (.mk M) (fun _ ⟨p, he, eq⟩ => eq ▸ hp p he)⟩

namespace Contract

theorem admitted_extend (C : Contract F) (f : Core.Hom F G) (A : Contract G) :
    (C.extend f A).admitted = Interpretation.reduct f ⁻¹' C.admitted ∩ A.admitted :=
  Proofs.admitted_extend C f A

/-- Exact range of reduct. In particular, a pinned primitive installation
only covers old models compatible with its designated implementation. -/
theorem reduct_image (C : Contract F) (f : Core.Hom F G) (A : Contract G) :
    Interpretation.reduct f '' (C.extend f A).admitted =
      C.admitted ∩ Interpretation.reduct f '' A.admitted := by
  rw [admitted_extend, Set.image_preimage_inter]

end Contract
end Silmaril.Logic.Lem.Development
