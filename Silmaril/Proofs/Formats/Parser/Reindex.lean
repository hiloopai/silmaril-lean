module

public import Silmaril.Formats.Parser.Reindex.Defs
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Silmaril.Formats.Parser.Relation.Thms

public section

namespace Silmaril.Proofs.Formats.Parser.Reindex

open Silmaril.Formats
open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.ParseAST

universe u u' u'' v

variable {S : Type u} {T : Type u'} {U : Type u''} {A : Type v} {B : Type v}

theorem sound_of_pull_sound {P : ParseAST T S} {R : ParseAST S A} {R' : ParseAST S B} {f : A → B}
    (covered : Covered P R) (saturated : Saturated P R')
    (h : Sound (pull P R) (pull P R') f) : Sound R R' f := by
  intro s a hR
  obtain ⟨t, hP⟩ := covered hR
  obtain ⟨s', hP', hR'⟩ := h ⟨s, hP, hR⟩
  exact saturated hR' ⟨t, hP', hP⟩

theorem eq_of_pull_eq {P : ParseAST T S} {R R' : ParseAST S A} (hR : Fits P R) (hR' : Fits P R')
    (h : pull P R = pull P R') : R = R' := by
  have forward : ∀ {R R' : ParseAST S A}, Fits P R → Fits P R' → pull P R = pull P R' →
      ∀ s a, R s a → R' s a := by
    intro R R' hR hR' h s a hs
    have sound : Sound (pull P R) (pull P R') id := fun t a ht => h ▸ ht
    exact sound_of_pull_sound hR.1 hR'.2 sound hs
  funext s a
  exact propext ⟨forward hR hR' h s a, forward hR' hR h.symm s a⟩

theorem fits_comp {P : ParseAST U T} {Q : ParseAST T S} {R : ParseAST S A}
    (hR : Fits Q R) (hpull : Fits P (pull Q R)) : Fits (comp P Q) R := by
  refine ⟨fun s a hs => ?_, fun s s' a hs ⟨u, ⟨t, hu, ht⟩, ⟨t', hu', ht'⟩⟩ => ?_⟩
  · obtain ⟨t, ht⟩ := hR.1 hs
    obtain ⟨u, hu⟩ := hpull.1 ⟨s, ht, hs⟩
    exact ⟨u, t, hu, ht⟩
  · obtain ⟨s'', ht'', hs''⟩ := hpull.2 ⟨s, ht, hs⟩ ⟨u, hu, hu'⟩
    exact hR.2 hs'' ⟨t', ht'', ht'⟩

theorem fits_ofPartial_iff {d : T → Option S} {R : ParseAST S A} :
    Fits (ofPartial d) R ↔ ∀ ⦃s a⦄, R s a → ∃ t, d t = some s := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun s s' a hs ⟨t, ht, ht'⟩ => ?_⟩⟩
  have : s = s' := Option.some.inj (ht.symm.trans ht')
  exact this ▸ hs

theorem sharedSource_coPartial_iff {S T : Type} {e : S → Option T} {s s' : S} :
    SharedSource (coPartial e) s s' ↔ (PER.ofDecoder e).rel s s' := Iff.rfl

theorem fits_coPartial_iff {S T : Type} {A : Type v} {e : S → Option T} {R : ParseAST S A} :
    Fits (coPartial e) R ↔
      (∀ ⦃s a⦄, R s a → (e s).isSome) ∧
        ∀ ⦃s s' a⦄, R s a → (PER.ofDecoder e).rel s s' → R s' a := by
  refine and_congr ?_ Iff.rfl
  refine forall₂_congr fun s a => imp_congr_right fun _ => ?_
  rw [Option.isSome_iff_exists]
  rfl

theorem per_pull_iff {P : ParseAST T S} {R : ParseAST S A} (hR : Fits P R) {t t' : T} :
    per (pull P R) t t' ↔ ∃ s s', P t s ∧ P t' s' ∧ per R s s' := by
  constructor
  · intro h
    induction h with
    | single step =>
      obtain ⟨a, ⟨s, hs, hR₁⟩, ⟨s', hs', hR₂⟩⟩ := step
      exact ⟨s, s', hs, hs', .single ⟨a, hR₁, hR₂⟩⟩
    | tail _ step ih =>
      obtain ⟨s₀, s₁, h₀, h₁, chain⟩ := ih
      obtain ⟨a, ⟨s₁', h₁', hR₁⟩, ⟨s₂, h₂, hR₂⟩⟩ := step
      have back : R s₁ a := hR.2 hR₁ ⟨_, h₁', h₁⟩
      exact ⟨s₀, s₂, h₀, h₂, .tail chain ⟨a, back, hR₂⟩⟩
  · rintro ⟨s, s', hs, hs', h⟩
    induction h generalizing t' with
    | single step =>
      obtain ⟨a, hR₁, hR₂⟩ := step
      exact .single ⟨a, ⟨_, hs, hR₁⟩, ⟨_, hs', hR₂⟩⟩
    | tail _ step ih =>
      obtain ⟨a, hR₁, hR₂⟩ := step
      obtain ⟨tb, hb⟩ := hR.1 hR₁
      exact .tail (ih hb) ⟨a, ⟨_, hb, hR₁⟩, ⟨_, hs', hR₂⟩⟩

open CategoryTheory in
theorem reindex_not_full_unsaturated :
    ¬ (CarrierObj.reindex.{0, 0, 0} (fun (_ : Unit) (_ : Bool) => True)).Full := by
  intro full
  let X : CarrierObj.{0, 0} Bool := ⟨Unit, fun b _ => b = true⟩
  let Y : CarrierObj.{0, 0} Bool := ⟨Unit, fun b _ => b = false⟩
  let f : (CarrierObj.reindex (fun (_ : Unit) (_ : Bool) => True)).obj X ⟶
      (CarrierObj.reindex (fun (_ : Unit) (_ : Bool) => True)).obj Y :=
    ⟨id, fun _ _ _ => ⟨false, trivial, rfl⟩⟩
  obtain ⟨g, _⟩ := full.map_surjective f
  exact Bool.noConfusion (g.sound (s := true) (a := ()) rfl)

open CategoryTheory in
theorem reindex_not_full_uncovered :
    ¬ (CarrierObj.reindex.{0, 0, 0} (ofPartial (fun (_ : Unit) => (none : Option Unit)))).Full := by
  intro full
  let X : CarrierObj.{0, 0} Unit := ⟨Unit, fun _ _ => True⟩
  let Y : CarrierObj.{0, 0} Unit := ⟨Unit, fun _ _ => False⟩
  let f : (CarrierObj.reindex (ofPartial (fun (_ : Unit) => (none : Option Unit)))).obj X ⟶
      (CarrierObj.reindex (ofPartial (fun (_ : Unit) => (none : Option Unit)))).obj Y :=
    ⟨id, fun _ _ ⟨_, h, _⟩ => nomatch h⟩
  obtain ⟨g, _⟩ := full.map_surjective f
  exact g.sound (s := ()) (a := ()) trivial

end Silmaril.Proofs.Formats.Parser.Reindex
