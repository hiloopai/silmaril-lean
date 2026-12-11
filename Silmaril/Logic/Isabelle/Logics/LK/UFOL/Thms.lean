module

public import Silmaril.Logic.Isabelle.Logics.LK.UFOL.Defs

/-! # Native first-order satisfaction and an isomorphism on observable models -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK

open Consequence.FirstOrder
open Institution.Examples
universe u

theorem sat_expand (m : LK0.Model) (j : Judgment) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m) (sentence j) ↔ sat m j :=
  Ground.concrete_iff code locallySound m j

theorem nd_iff (m : LK0.Model) (j : ND.Seq LK0.signature) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m) (sentence (LK0.Native.judgment j)) ↔
      j.ValidIn m :=
  (sat_expand m _).trans (LK0.Native.validIn m j)

theorem fol_iff (m : LK0.Model) (j : FOL.Seq) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m)
      (sentence (LK0.Native.judgment j.toUFOL)) ↔ j.ValidIn (FOL.models m) :=
  (nd_iff m _).trans (FOL.validIn_toUFOL m j)

theorem ufol_iff (m : LK0.Model) (p : UFOL.Sentence LK0.signature) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m)
      (sentence (LK0.Native.judgment ⟨0, [], p⟩)) ↔ (UFOL.institution.obj LK0.signature).Sat m p := by
  rw [nd_iff]
  change (∀ ρ, (∀ q ∈ [], UFOL.Formula.Holds m q ρ) → UFOL.Formula.Holds m p ρ) ↔
    UFOL.Formula.Holds m p Fin.elim0
  simp [Subsingleton.elim (finZeroElim : Fin 0 → m.carrier) Fin.elim0]

namespace UFOLImage

open CategoryTheory Institution

theorem encode_injective : Function.Injective encode := by
  intro a b h
  apply LK0.Native.formula_injective
  simpa [LK0.Native.judgment, LK0.FirstOrder.seq, LK0.FirstOrder.claim] using Ground.sentence_injective code h

theorem sat_representative (x : Ground.Observations.{u} truth) (p : Sentence) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (representative x) (encode p) ↔ p ∈ x.down.val :=
  (ufol_iff _ p).trans (Set.ext_iff.mp x.down.property.choose_spec p)

theorem representative_injective : Function.Injective representative.{u} := by
  intro x y h
  refine ULift.ext (Subtype.ext (Set.ext fun p => ?_))
  rw [← sat_representative, ← sat_representative, h]

/-- At the fixed native signature and up to elementary equivalence, with
identity model morphisms on both sides. -/
noncomputable def iso : Ground.concrete.{u} truth ≅ fragment.{u} :=
  Syntactic.roomsToInstitutions.mapIso
    (Image.iso (R := (rooms.{u} axioms).obj Ground.signature)
      (fun (x : Ground.Observations.{u} truth) (p : Sentence) => p ∈ x.down.val)
      ⟨encode, encode_injective⟩ ⟨representative, representative_injective⟩ sat_representative)

end UFOLImage

end Silmaril.Logic.Isabelle.Logics.LK
