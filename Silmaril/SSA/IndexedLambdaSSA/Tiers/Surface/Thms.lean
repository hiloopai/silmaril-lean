module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Thms

/-!
# Changing the lower-tier sentence presentation by checking the spelling

Each isomorphism factors through the selected presentation checked on
expansion. Both steps keep the native categories and reducts.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open Silmaril.Isotope CategoryTheory Silmaril.Logic.Institution Semantics
open Isotope.Institution (InstrSig)

universe u v

variable {τ ε ν : Type u} [DecidableEq ν] [TypeFormers τ]
  (p : Profile) (Γ : Ctx ν τ) {P Q : InstrSig τ ε} {i : Theory.TypingIndex τ}
  (D : τ → Type v) [ProductModel D] [UnitModel D]

namespace Seq.Checked

def algebra : InstrSig τ ε ⥤ Room := Institution.present (Seq.algebra p Γ) (forget p Γ)

def algebraIso : algebra (ε := ε) p Γ ≅ Isotope.Institution.LetSeq.inst Γ :=
  Institution.toBinary (Seq.algebra p Γ) (forget p Γ) ≪≫ Seq.algebraIso p Γ

theorem algebra_map (g : P ⟶ Q) (a b : Checked p Γ P i) :
    ((algebra p Γ).map g).sen (equate a b) = equate (map g a) (map g b) := by
  refine (forget p Γ Q).injective ((Institution.map_expand (Seq.algebra p Γ) (forget p Γ) g _).trans ?_)
  erw [forget_equate a b, forget_equate (map g a) (map g b)]
  exact Seq.algebra_map g a.val b.val

theorem algebra_reduct (g : P ⟶ Q) :
    ((algebra p Γ).map g).mod = ((Isotope.Institution.LetSeq.inst Γ).map g).mod := rfl

theorem sat_algebra (M : ((algebra p Γ).obj P).Mod) (a b : Checked p Γ P i) :
    ((algebra p Γ).obj P).Sat M (equate a b) ↔
      ((Seq.algebra p Γ).obj P).Sat M (Seq.equate a.val b.val) :=
  iff_of_eq (congrArg (((Seq.algebra p Γ).obj P).Sat M) (forget_equate a b))

def relational : InstrSig τ ε ⥤ Room := Institution.present (Seq.relational p Γ D) (forget p Γ)

def relationalIso : relational (ε := ε) p Γ D ≅ Isotope.Institution.Relational.LetSeq.institution D Γ :=
  Institution.toBinary (Seq.relational p Γ D) (forget p Γ) ≪≫ Seq.relationalIso p Γ D

theorem relational_map (g : P ⟶ Q) (a b : Checked p Γ P i) :
    ((relational p Γ D).map g).sen (equate a b) = equate (map g a) (map g b) := by
  refine (forget p Γ Q).injective ((Institution.map_expand (Seq.relational p Γ D) (forget p Γ) g _).trans ?_)
  erw [forget_equate a b, forget_equate (map g a) (map g b)]
  exact Seq.relational_map D g a.val b.val

theorem relational_reduct (g : P ⟶ Q) :
    ((relational p Γ D).map g).mod = Isotope.Institution.Relational.Model.reductFunctor D g := rfl

theorem sat_relational (M : Isotope.Institution.Relational.Model D P) (a b : Checked p Γ P i) :
    ((relational p Γ D).obj P).Sat M (equate a b) ↔
      ((Seq.relational p Γ D).obj P).Sat M (Seq.equate a.val b.val) :=
  iff_of_eq (congrArg (((Seq.relational p Γ D).obj P).Sat M) (forget_equate a b))

end Seq.Checked

namespace Case.Checked

def algebra : InstrSig τ ε ⥤ Room := Institution.present (Case.algebra p Γ) (forget p Γ)

def algebraIso : algebra (ε := ε) p Γ ≅ Isotope.Institution.LetCase.inst Γ :=
  Institution.toBinary (Case.algebra p Γ) (forget p Γ) ≪≫ Case.algebraIso p Γ

theorem algebra_map (g : P ⟶ Q) (a b : Checked p Γ P i) :
    ((algebra p Γ).map g).sen (equate a b) = equate (map g a) (map g b) := by
  refine (forget p Γ Q).injective ((Institution.map_expand (Case.algebra p Γ) (forget p Γ) g _).trans ?_)
  erw [forget_equate a b, forget_equate (map g a) (map g b)]
  exact Case.algebra_map g a.val b.val

theorem algebra_reduct (g : P ⟶ Q) :
    ((algebra p Γ).map g).mod = ((Isotope.Institution.LetCase.inst Γ).map g).mod := rfl

theorem sat_algebra (M : ((algebra p Γ).obj P).Mod) (a b : Checked p Γ P i) :
    ((algebra p Γ).obj P).Sat M (equate a b) ↔
      ((Case.algebra p Γ).obj P).Sat M (Case.equate a.val b.val) :=
  iff_of_eq (congrArg (((Case.algebra p Γ).obj P).Sat M) (forget_equate a b))

variable [CoproductModel D]

def relational : InstrSig τ ε ⥤ Room := Institution.present (Case.relational p Γ D) (forget p Γ)

def relationalIso : relational (ε := ε) p Γ D ≅ Isotope.Institution.Relational.LetCase.institution D Γ :=
  Institution.toBinary (Case.relational p Γ D) (forget p Γ) ≪≫ Case.relationalIso p Γ D

theorem relational_map (g : P ⟶ Q) (a b : Checked p Γ P i) :
    ((relational p Γ D).map g).sen (equate a b) = equate (map g a) (map g b) := by
  refine (forget p Γ Q).injective ((Institution.map_expand (Case.relational p Γ D) (forget p Γ) g _).trans ?_)
  erw [forget_equate a b, forget_equate (map g a) (map g b)]
  exact Case.relational_map D g a.val b.val

theorem relational_reduct (g : P ⟶ Q) :
    ((relational p Γ D).map g).mod = Isotope.Institution.Relational.Model.reductFunctor D g := rfl

theorem sat_relational (M : Isotope.Institution.Relational.Model D P) (a b : Checked p Γ P i) :
    ((relational p Γ D).obj P).Sat M (equate a b) ↔
      ((Case.relational p Γ D).obj P).Sat M (Case.equate a.val b.val) :=
  iff_of_eq (congrArg (((Case.relational p Γ D).obj P).Sat M) (forget_equate a b))

end Case.Checked

end Silmaril.SSA.IndexedLambdaSSA.Tiers
