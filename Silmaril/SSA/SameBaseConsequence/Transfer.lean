module

public import Silmaril.SSA.SameBaseConsequence.Return
public import Silmaril.SSA.SameBaseConsequence.Separation

/-! # The separating loop as a label equation and as four SSA equations -/

public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open CategoryTheory _root_.SSA Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u z

/-- A split signature extension can always carry the categorical
countermodel. The sentences in the target have the indicated link. -/
theorem map_separation {S : Sig} (f : signature ⟶ S) (r : S ⟶ signature) (h : f ≫ r = 𝟙 _) :
    (((Freyd.iter .imp).monadicIsos (Type u)).room S).Entails
        (Sentence.map f '' premises) (conclusion.map f) ∧
      ¬ (((Freyd.iter.{u,u,u+1} .imp).categoricalIsos (Type u)).room S).Entails
        (Sentence.map f '' premises) (conclusion.map f) :=
  ⟨(((Freyd.iter .imp).monadicIsos (Type u)).entails_iff f r h _ _).mp monadic_entails,
    fun e => categorical_not_entails
      ((((Freyd.iter .imp).categoricalIsos (Type u)).entails_iff f r h _ _).mpr e)⟩

/-- An equation translation preserving and reflecting satisfaction on
each model gives the same separation. The categorical countermodel
remains the one with the moving exit. -/
theorem transfer {L : Language.{1, 0, 0} Sig} (F : Freyd.Fragment.{u, u, u+1, z} L)
    (t : Sentence (direct .imp) signature → Sentence L signature)
    (h : ∀ (M : Categorical (Type u) signature) p,
      ((F.categoricalIsos (Type u)).room signature).Sat M (t p) ↔ (categorical (Type u)).Sat M p) :
    ((F.monadicIsos (Type u)).room signature).Entails (t '' premises) (t conclusion) ∧
      ¬ ((F.categoricalIsos (Type u)).room signature).Entails (t '' premises) (t conclusion) :=
  ⟨fun M a => (h ((embed _ _).obj M) _).mpr (monadic_entails M
      (fun q hq => (h ((embed _ _).obj M) q).mp (a _ ⟨q, hq, rfl⟩))),
    fun e => categorical_not_entails fun I a => (h I _).mp (e I
      (fun _ ⟨q, hq, he⟩ => he ▸ (h I q).mpr (a q hq)))⟩

theorem label_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toLabel
    ((Freyd.lab.monadicIsos (Type u)).room signature).Entails (t '' premises) (t conclusion) ∧
      ¬ ((Freyd.lab.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        (t '' premises) (t conclusion) :=
  transfer Freyd.lab _ sat_label

theorem lexical_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toLexical.equation
    ((Freyd.lexical.monadicIsos (Type u)).room signature).Entails (t '' premises) (t conclusion) ∧
      ¬ ((Freyd.lexical.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        (t '' premises) (t conclusion) :=
  transfer Freyd.lexical _ sat_lexical

theorem anf_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toAnf.equation
    ((Freyd.anfRegion.monadicIsos (Type u)).room signature).Entails (t '' premises) (t conclusion) ∧
      ¬ ((Freyd.anfRegion.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        (t '' premises) (t conclusion) :=
  transfer Freyd.anfRegion _ sat_anf

theorem strict_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toStrict.equation
    ((Freyd.strictRegion.monadicIsos (Type u)).room signature).Entails (t '' premises) (t conclusion) ∧
      ¬ ((Freyd.strictRegion.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        (t '' premises) (t conclusion) :=
  transfer Freyd.strictRegion _ sat_strict

theorem program_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toProgram.equation
    ((Freyd.program.monadicIsos (Type u)).room signature).Entails (t '' premises) (t conclusion) ∧
      ¬ ((Freyd.program.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        (t '' premises) (t conclusion) :=
  transfer Freyd.program _ sat_program

end Silmaril.SSA.SameBaseConsequence.Orbit
