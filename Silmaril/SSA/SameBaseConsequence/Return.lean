module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSatisfaction
import Silmaril.Proofs.SSA.SameBaseConsequence.Return

/-!
# Returning the result of a direct computation through a singleton exit

Use Neel Krishnaswami's lexical, ANF, strict and checked SSA
translations in `ssa-v2`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.SameBaseConsequence

open CategoryTheory _root_.SSA Silmaril.SSA.CalculusInstitution

variable {ε : Eff} {S : Sig} {Γ : Ctx S} {A : S.Ty}

/-- Bind once, then branch to the sole exit. -/
def singleExit (t : Tm S ε Γ A) : Rgn S Γ [A] := .let_ t (.br .z (.var .z))

def toLexical : Lowering (direct ε) regions :=
  ⟨fun j => (j.1, [j.2]), fun t => singleExit t⟩

def toAnf : Lowering (direct ε) anf :=
  ⟨fun j => (j.1, [j.2]), fun t => (singleExit t).ANF⟩

def toStrict : Lowering (direct ε) strict :=
  ⟨fun j => (j.1, [j.2]), fun t => (singleExit t).strict⟩

/-- Erasure includes a chosen dominance derivation. -/
noncomputable def toProgram : Lowering (direct ε) ordinary :=
  ⟨fun j => (j.1, [j.2]), fun t => (singleExit t).strict.erase⟩

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- The extra summand in the exit record is initial. Postcomposition
with the right injection therefore has a left inverse. -/
theorem singleExit_iff {K : IndexedElgotFreyd.{w} V} (I : Interp S K) (t s : Tm S ε Γ A) :
    I.interpL (singleExit t).tr = I.interpL (singleExit s).tr ↔ I.interp t = I.interp s :=
  Silmaril.Proofs.SSA.SameBaseConsequence.single_exit I t s

variable (M : Freyd.KleisliImage.Categorical V S) (p : Sentence (direct ε) S)

/-- These tests also apply to a monadic model via the existing inclusion. -/
theorem sat_label :
    ((Freyd.lab.categoricalIsos V).room S).Sat M (p.translate toLabel) ↔
      (((Freyd.iter ε).categoricalIsos V).room S).Sat M p :=
  Freyd.holds_C (Freyd.world id) ε _ ⟨⟨M.bg, (M.restrict p.link).interp⟩⟩ p.equation

theorem sat_lexical :
    ((Freyd.lexical.categoricalIsos V).room S).Sat M (p.translate toLexical.equation) ↔
      (((Freyd.iter ε).categoricalIsos V).room S).Sat M p :=
  singleExit_iff (M.restrict p.link).interp p.equation.lhs p.equation.rhs

theorem sat_anf :
    ((Freyd.anfRegion.categoricalIsos V).room S).Sat M (p.translate toAnf.equation) ↔
      (((Freyd.iter ε).categoricalIsos V).room S).Sat M p :=
  (iff_of_eq (congrArg₂ Eq ((M.restrict p.link).interp.sound_lab (singleExit p.equation.lhs).ANF_eqv)
    ((M.restrict p.link).interp.sound_lab (singleExit p.equation.rhs).ANF_eqv))).trans (sat_lexical M p)

theorem sat_strict :
    ((Freyd.strictRegion.categoricalIsos V).room S).Sat M (p.translate toStrict.equation) ↔
      (((Freyd.iter ε).categoricalIsos V).room S).Sat M p :=
  (iff_of_eq (congrArg₂ Eq ((M.restrict p.link).interp.sound_lab (singleExit p.equation.lhs).strict_eqv)
    ((M.restrict p.link).interp.sound_lab (singleExit p.equation.rhs).strict_eqv))).trans (sat_lexical M p)

theorem sat_program :
    ((Freyd.program.categoricalIsos V).room S).Sat M (p.translate toProgram.equation) ↔
      (((Freyd.iter ε).categoricalIsos V).room S).Sat M p :=
  ((Freyd.eraseStrict (Freyd.world id)).satisfaction S ⟨⟨M.bg, M.interp⟩⟩
    (p.translate toStrict.equation)).trans (sat_strict M p)

end Silmaril.SSA.SameBaseConsequence
