module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.HOLCF.Domain

public section

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs

open CategoryTheory Institution HOLLight
open Institution.Metatheory (HolSig)

universe u

theorem valid_closed {P : HOLLight.Model.{u} signature.sig → Prop}
    (q : HOL.Shallow.Quote signature [] (fun M _ _ _ _ => P M))
    (M : HOLLight.Model.{u} signature.sig) : Pure.Valid (Isabelle.HOL.expand M) q.sentence ↔ P M := by
  rw [q.valid_iff]
  exact ⟨fun h => h (fun _ => Carrier.unit) (fun _ _ => Classical.choice inferInstance)
    (fun _ => False), fun h _ _ _ => h⟩

theorem law_valid (M : HOLLight.Model.{u} signature.sig) (l : Law) :
    Pure.Valid (Isabelle.HOL.expand M) l.sentence ↔ (read M).law l := by
  have he : l.sentence = l.quote.{u}.sentence := by cases l <;> rfl
  rw [he]
  exact valid_closed _ M

theorem rule_valid (M : HOLLight.Model.{u} signature.sig) (r : Rule) :
    Pure.Valid (Isabelle.HOL.expand M) r.sentence ↔ (read M).rule r := by
  have he : r.sentence = r.quote.{u}.sentence := by cases r <;> rfl
  rw [he]
  exact valid_closed _ M

variable {S : HolSig}

private theorem atInstance_iff {α : Type} (f : α → Pure.Sentence signature)
    (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ (Pure.room S).modelsOf ((atInstance f).obj S) ↔
      ∀ (h : signature ≤ S) (i : α), Pure.Valid (M.reduct h) (f i) := by
  constructor
  · intro hM h i
    exact ((Pure.corridor h).sat (Discrete.mk M) (f i)).mp (hM _ ⟨h, i, rfl⟩)
  · rintro hM _ ⟨h, i, rfl⟩
    exact ((Pure.corridor h).sat (Discrete.mk M) (f i)).mpr (hM h i)

theorem definitions_iff (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ (Pure.room S).modelsOf (definitions.obj S) ↔
      M.judge = Carrier.Truth ∧ Interprets M.object := by
  rcases M with ⟨m, j⟩
  constructor
  · intro h
    have hj : j = Carrier.Truth := (HOL.Native.models_iff ⟨m, j⟩).mp (fun p hp => h p (.inl hp))
    subst j
    have laws := (atInstance_iff Law.sentence (Isabelle.HOL.expand m)).mp (fun p hp => h p (.inr hp))
    exact ⟨rfl, fun k => of_laws fun l => (law_valid _ l).mp (laws k l)⟩
  · rintro ⟨rfl, h⟩
    have hL := (atInstance_iff Law.sentence (Isabelle.HOL.expand m)).mpr fun k l =>
      (law_valid _ l).mpr ((h k).elim fun r => laws r l)
    exact fun p hp => hp.elim (HOL.Native.expand_models m p) (hL p)

theorem models_iff (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ (Pure.room S).modelsOf (axioms.obj S) ↔
      M.judge = Carrier.Truth ∧ Interprets M.object := by
  refine ⟨fun h => (definitions_iff M).mp (fun p hp => h p (.inl hp)), ?_⟩
  rcases M with ⟨m, j⟩
  rintro ⟨rfl, h⟩
  have hd := (definitions_iff (Isabelle.HOL.expand m)).mpr ⟨rfl, h⟩
  have hR := (atInstance_iff Rule.sentence (Isabelle.HOL.expand m)).mpr fun k r =>
    (rule_valid _ r).mpr ((h k).elim fun a => rules a r)
  exact fun p hp => hp.elim (hd p) (hR p)

end Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs
