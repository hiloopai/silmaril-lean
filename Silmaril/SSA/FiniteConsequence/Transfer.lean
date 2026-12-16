module

public import Silmaril.SSA.FiniteConsequence.Separation
public import Silmaril.SSA.SameBaseConsequence.Return

/-! # The one-premise rewrite in the label and SSA institutions -/

public section

namespace Silmaril.SSA.FiniteConsequence.Freeze

open _root_.SSA Silmaril.SSA.CalculusInstitution Freyd.KleisliImage
open Silmaril.SSA.SameBaseConsequence Orbit

universe u z

/-- Transport the side condition and the rewrite together. -/
theorem transfer {L : Language.{1, 0, 0} Sig} (F : Freyd.Fragment.{u, u, u+1, z} L)
    (t : Sentence (direct .imp) signature → Sentence L signature)
    (h : ∀ (M : Categorical (Type u) signature) p,
      ((F.categoricalIsos (Type u)).room signature).Sat M (t p) ↔ (categorical (Type u)).Sat M p) :
    ((F.monadicIsos (Type u)).room signature).Entails {t invariant} (t rewrite) ∧
      ¬ ((F.categoricalIsos (Type u)).room signature).Entails {t invariant} (t rewrite) :=
  ⟨fun M a => (h ((embed _ _).obj M) _).mpr (monadic_entails M
    (fun _ e => (Set.mem_singleton_iff.mp e).symm ▸ (h ((embed _ _).obj M) _).mp (a _ rfl))),
   fun e => witness_fails ((h witness _).mp (e witness
    (fun _ b => (Set.mem_singleton_iff.mp b).symm ▸ (h witness _).mpr witness_invariant)))⟩

theorem label_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toLabel
    ((Freyd.lab.monadicIsos (Type u)).room signature).Entails {t invariant} (t rewrite) ∧
      ¬ ((Freyd.lab.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        {t invariant} (t rewrite) :=
  transfer Freyd.lab _ sat_label

theorem lexical_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toLexical.equation
    ((Freyd.lexical.monadicIsos (Type u)).room signature).Entails {t invariant} (t rewrite) ∧
      ¬ ((Freyd.lexical.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        {t invariant} (t rewrite) :=
  transfer Freyd.lexical _ sat_lexical

theorem anf_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toAnf.equation
    ((Freyd.anfRegion.monadicIsos (Type u)).room signature).Entails {t invariant} (t rewrite) ∧
      ¬ ((Freyd.anfRegion.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        {t invariant} (t rewrite) :=
  transfer Freyd.anfRegion _ sat_anf

theorem strict_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toStrict.equation
    ((Freyd.strictRegion.monadicIsos (Type u)).room signature).Entails {t invariant} (t rewrite) ∧
      ¬ ((Freyd.strictRegion.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        {t invariant} (t rewrite) :=
  transfer Freyd.strictRegion _ sat_strict

theorem program_separation :
    let t := Sentence.translate (S := signature) (L := direct .imp) toProgram.equation
    ((Freyd.program.monadicIsos (Type u)).room signature).Entails {t invariant} (t rewrite) ∧
      ¬ ((Freyd.program.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails
        {t invariant} (t rewrite) :=
  transfer Freyd.program _ sat_program

end Silmaril.SSA.FiniteConsequence.Freeze
