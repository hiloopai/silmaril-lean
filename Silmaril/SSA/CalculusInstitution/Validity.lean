module

public import Silmaril.SSA.CalculusInstitution.Lexical
public import Silmaril.SSA.Krishnaswami.Lex.Sem.Thms

/-! # Provability and validity for λ_iter, λ_lab and lexical SSA -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe w v u i

variable {H : Type i} (b : H → World.{w, v, u}) {S T : Sig} (f : S ⟶ T)

/-- Soundness of local proofs survives arbitrary change of vocabulary,
in any family of backgrounds. -/
theorem iter_sound (e : Equation (direct .imp) S) (h : Eqv e.lhs e.rhs)
    (M : (((iter .imp).inFamily b).room T).Mod) :
    (((iter .imp).inFamily b).room T).Sat M ⟨S, f, e⟩ :=
  (restrict f M.as.2).sound h

theorem pure_sound (e : Equation (direct .pure) S) (h : VEqv e.lhs e.rhs)
    (M : ((pure.inFamily b).room T).Mod) :
    ((pure.inFamily b).room T).Sat M ⟨S, f, e⟩ :=
  (restrict f M.as.2).sound_val h

theorem lab_sound (e : Equation labels S) (h : LEqv e.lhs e.rhs)
    (M : ((lab.inFamily b).room T).Mod) :
    ((lab.inFamily b).room T).Sat M ⟨S, f, e⟩ :=
  (restrict f M.as.2).sound_lab h

theorem lexical_sound (e : Equation regions S) (h : Rgn.Eqv e.lhs e.rhs)
    (M : ((lexical.inFamily b).room T).Mod) :
    ((lexical.inFamily b).room T).Sat M ⟨S, f, e⟩ :=
  (restrict f M.as.2).sound_lab h

/-- The term model is among the small categorical models. Thus validity of
native impure equations detects provability, without an expansion hypothesis. -/
theorem iter_valid_iff (e : Equation (direct .imp) S) :
    (∀ M, ((iter.{0, 0, 0} .imp).categorical.room S).Sat M e.native) ↔ Eqv e.lhs e.rhs :=
  ⟨fun h => Syn.interp_eq_iff.mp (h ⟨⟨⟨Syn S, Syn.K S⟩, Syn.interp S⟩⟩),
   fun h M => M.as.2.sound h⟩

theorem lab_valid_iff (e : Equation labels S) :
    (∀ M, (lab.{0, 0, 0}.categorical.room S).Sat M e.native) ↔ LEqv e.lhs e.rhs :=
  ⟨fun h => Syn.interpL_eq_iff.mp (h ⟨⟨⟨Syn S, Syn.K S⟩, Syn.interp S⟩⟩),
   fun h M => M.as.2.sound_lab h⟩

theorem lexical_valid_iff (e : Equation regions S) :
    (∀ M, (lexical.{0, 0, 0}.categorical.room S).Sat M e.native) ↔ Rgn.Eqv e.lhs e.rhs :=
  lab_valid_iff (regionToLabel.equation S e)

end Silmaril.SSA.CalculusInstitution.Freyd
