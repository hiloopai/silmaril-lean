module

public import Silmaril.Logic.HOL4.FromLem.Basic.Product

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Basic Silmaril.Logic.HOL4.FromLem.Basic.Product

variable {O : TypeOps} {L : Library O} (A B : Ty O 0)

theorem equations_iff (N : Model (sig L)) :
    (equations L A B).closed N = true ↔ Laws N A B := by
  have laws : Laws N A B ↔
      (∀ x y, (fstT L A B).closed N ((mkT L A B).closed N x y) = x) ∧
      (∀ x y, (sndT L A B).closed N ((mkT L A B).closed N x y) = y) ∧
      (∀ p, (mkT L A B).closed N ((fstT L A B).closed N p) ((sndT L A B).closed N p) = p) :=
    ⟨fun h => ⟨h.left, h.right, h.eta⟩, fun ⟨l, r, e⟩ => ⟨l, r, e⟩⟩
  erw [laws, equations, Term.closed, Term.denote_conj_iff, Term.denote_conj_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  all_goals
    repeat' apply (Term.denote_all_iff _ _ _).trans; apply forall_congr'; intro
    exact Term.denote_eq_iff _ _ _ _

theorem model_laws {T : Lem.Core.TypeModel} {H : Families O} (std : Standard L H) :
    Laws (model std) A B := by
  let e := carrier A B std
  constructor
  · intro x y
    change (cast e (cast e.symm (x, y))).1 = x
    erw [cast_cast]; rfl
  · intro x y
    change (cast e (cast e.symm (x, y))).2 = y
    erw [cast_cast]; rfl
  · intro p
    change cast e.symm ((cast e p).1, (cast e p).2) = p
    erw [cast_cast]; rfl

variable {N : Model (sig L)}
  (f : Value N.families A → Value N.families A → Bool)
  (g : Value N.families B → Value N.families B → Bool)

theorem by_true (p q : Value N.families (prod L A B)) :
    (byT L A B).closed N f g p q = true ↔
      f ((fstT L A B).closed N p) ((fstT L A B).closed N q) = true ∧
      g ((sndT L A B).closed N p) ((sndT L A B).closed N q) = true := by
  unfold byT Term.closed
  simp only [Term.denote]
  erw [Term.denote_conj_iff]
  rfl

theorem by_eq_iff (h : Laws N A B) :
    (byT L A B).closed N f g = (eqT (prod L A B)).closed N ↔
      (∀ x y, f x y = true ↔ x = y) ∧ (∀ x y, g x y = true ↔ x = y) := by
  let e := h.coordinates
  have eq (p q : Value N.families (prod L A B)) :
      (eqT (prod L A B)).closed N p q = true ↔ (e p).1 = (e q).1 ∧ (e p).2 = (e q).2 :=
    (eqT_true N _ _ p q).trans (e.injective.eq_iff.symm.trans Prod.ext_iff)
  constructor
  · intro same
    have onPairs (x y : Value N.families A) (b c : Value N.families B) :
        f x y = true ∧ g b c = true ↔ x = y ∧ b = c := by
      let p := e.symm (x, b)
      let q := e.symm (y, c)
      have law := (by_true A B f g p q).symm.trans (same.symm ▸ eq p q)
      change (f (e p).1 (e q).1 = true ∧ g (e p).2 (e q).2 = true ↔ _) at law
      simpa only [p, q, Equiv.apply_symm_apply] using law
    let x := @HOL.defaultValue _ N.families.toHOL A.lower
    let b := @HOL.defaultValue _ N.families.toHOL B.lower
    obtain ⟨hx, hb⟩ := (onPairs x x b b).2 ⟨rfl, rfl⟩
    exact ⟨fun v w => by simpa [hb] using onPairs v w b b,
      fun v w => by simpa [hx] using onPairs x x v w⟩
  · rintro ⟨hf, hg⟩
    funext p q
    apply Bool.eq_iff_iff.mpr
    erw [by_true, hf, hg, eq]
    rfl

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic
