module

public import Silmaril.SSA.CalculusInstitution.InlineThms
public import Silmaril.SSA.CalculusInstitution.Validity
public import Silmaril.SSA.CalculusInstitution.Ordinary

/-! # Testing validity in a changed signature by native derivability -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd

open CategoryTheory _root_.SSA

variable {S T : Sig}

/-- A local equation need not be derivable to become valid after its
instructions are identified. Test derivability of the *inlined* equation. -/
theorem iter_linked_iff (p : Sentence (direct .imp) S) :
    (∀ M, ((iter.{0, 0, 0} .imp).categorical.room S).Sat M p) ↔
      Eqv (inlineIter p).lhs (inlineIter p).rhs :=
  (forall_congr' (sat_inlineIter id p)).trans (iter_valid_iff _)

theorem lab_linked_iff (p : Sentence labels S) :
    (∀ M, (lab.{0, 0, 0}.categorical.room S).Sat M p) ↔
      LEqv (inlineLab p).lhs (inlineLab p).rhs :=
  (forall_congr' (sat_inlineLab id p)).trans (lab_valid_iff _)

/-- Compile to label syntax locally, then substitute the signature map. -/
def inlineRegion (p : Sentence regions S) : Equation labels S :=
  inlineLab (p.translate regionToLabel.equation)

def inlineProgram (p : Sentence ordinary S) : Equation labels S :=
  inlineRegion (p.translate programToRegion.equation)

theorem lexical_linked_iff (p : Sentence regions S) :
    (∀ M, (lexical.{0, 0, 0}.categorical.room S).Sat M p) ↔
      LEqv (inlineRegion p).lhs (inlineRegion p).rhs :=
  lab_linked_iff (p.translate regionToLabel.equation)

theorem ordinary_linked_iff (p : Sentence ordinary S) :
    (∀ M, (program.{0, 0, 0}.categorical.room S).Sat M p) ↔
      LEqv (inlineProgram p).lhs (inlineProgram p).rhs :=
  lexical_linked_iff (p.translate programToRegion.equation)

/-- Soundness, reduct and the target term model transport proofs, including
uniformity, without an induction over the equational rules. -/
theorem map_eqv (f : SigMap S T) {Γ : Ctx S} {A : S.Ty} {a b : Tm S .imp Γ A}
    (h : Eqv a b) : Eqv (f.tm a) (f.tm b) :=
  (iter_linked_iff ⟨S, f, ⟨(Γ, A), a, b⟩⟩).mp (iter_sound id f _ h)

theorem map_leqv (f : SigMap S T) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {a b : LTm S Γ L P}
    (h : LEqv a b) : LEqv (f.ltm a) (f.ltm b) :=
  (lab_linked_iff ⟨S, f, ⟨(Γ, L, P), a, b⟩⟩).mp (lab_sound id f _ h)

end Silmaril.SSA.CalculusInstitution.Freyd
