module

public import Silmaril.Logic.HOL4.TypeDefinition.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4.TypeDefinition

open Silmaril.Logic Silmaril.Logic.HOL4

variable {O : TypeOps} {S : Signature O} (d : TypeDefinition S) (X : Model d.target)

theorem inverse_iff : d.inverse.closed X = true ↔ ∀ x, d.abstr.closed X (d.repr.closed X x) = x := by
  dsimp only [TypeDefinition.inverse, Term.closed]
  erw [Term.denote_eq_iff]
  exact funext_iff

theorem range_iff : d.rangeEq.closed X = true ↔
    ∀ y, d.pred.closed (X.reduct d.inclusion) y = true ↔ d.repr.closed X (d.abstr.closed X y) = y := by
  classical
  dsimp only [TypeDefinition.rangeEq, Term.closed]
  erw [Term.denote_eq_iff, Term.denote_map]
  change (fun y => decide (d.repr.closed X (d.abstr.closed X y) = y)) =
    d.pred.closed (X.reduct d.inclusion) ↔ _
  erw [funext_iff]
  have aux (p : Prop) (b : Bool) : decide p = b ↔ (b = true ↔ p) := by cases b <;> simp
  exact forall_congr' fun y => aux _ _

/-- Existence forces a nonempty old subset, even for arbitrary bijections. -/
theorem necessary (hi : d.inverse.closed X = true) (hr : d.rangeEq.closed X = true) :
    ∃ y, d.pred.closed (X.reduct d.inclusion) y = true := by
  let x := @HOL.defaultValue _ X.families.toHOL d.ty.lower
  exact ⟨d.repr.closed X x, ((range_iff d X).1 hr _).2 (congrArg _ ((inverse_iff d X).1 hi x))⟩

private theorem subset_ops {A B : Type} (P : A → Bool) (h : ∃ x, P x = true)
    (e : B = {x // P x = true}) :
    ∃ (r : B → A) (a : A → B), (∀ x, a (r x) = x) ∧ (∀ y, P y = true ↔ r (a y) = y) := by
  subst B
  obtain ⟨w, hw⟩ := h
  let a (y : A) : {x // P x = true} := if ok : P y then ⟨y, ok⟩ else ⟨w, hw⟩
  refine ⟨Subtype.val, a, fun x => by simp [a, x.property], fun y => ?_⟩
  exact ⟨fun hy => by simp [a, hy], fun e => e ▸ (a y).property⟩

private theorem subset_eq {A B : Type} {P : A → Bool} {Q : B → Bool} (e : A = B) (h : HEq P Q) :
    {x // P x = true} = {y // Q y = true} := by cases e; cases h; rfl

private theorem exists_eq {A B : Type} {P : A → Bool} {Q : B → Bool} (e : A = B) (h : HEq P Q) :
    (∃ x, P x = true) ↔ ∃ y, Q y = true := by cases e; cases h; rfl

private theorem realize_subset (M : Model S) (h : ∃ y, d.pred.closed M y = true) :
    ∃ N : Model S, M.AgreeOutside d.key N ∧
      ∃ (r : Value N.families d.repTy) (a : Value N.families d.absTy),
        (∀ x, a (r x) = x) ∧ (∀ y, d.pred.closed N y = true ↔ r (a y) = y) := by
  let W : HOL.Pointed := ⟨{y // d.pred.closed M y = true}, ⟨h.choose, h.choose_spec⟩⟩
  let H := M.families.install d.key d.slot W
  have agree := M.families.install_agrees d.key d.slot W
  let N := M.reassign H agree
  have ok := M.reassign_agrees H agree
  have e := agree.value_eq d.base (Bool.and_eq_true_iff.mp (d.pred.avoids_type d.prior)).1
  have hp := ok.closed d.pred d.prior
  have hw : Value H d.ty = W.carrier :=
    congrArg HOL.Pointed.carrier (M.families.installed d.key d.slot d.external W)
  exact ⟨N, ok, subset_ops _ ((exists_eq e hp).mp h) (hw.trans (subset_eq e hp))⟩

private theorem closed_heq {A : Ty O 0} (t : Term S [] A) {M N : Model S} (eq : M = N) :
    HEq (t.closed M) (t.closed N) := by cases eq; rfl

private theorem map_give (f : FreshName S) (M : Model S) {A B : Ty O 0}
    (t : Term S [] B) (x : Value M.families A) :
    (t.map (f.inclusion _)).closed (f.give A M x) = t.closed M := by
  have eq := t.denote_map (f.inclusion _) (f.give A M x) (@HOL.emptyBoundEnv _ M.families.toHOL)
  exact eq.trans (eq_of_heq (closed_heq t (f.reduct_give M A x)))

theorem expand (M : Model S) (h : ∃ y, d.pred.closed M y = true) :
    ∃ Y : Model d.target, M.AgreeOutside d.key (Y.reduct d.inclusion) ∧
      d.inverse.closed Y = true ∧ d.rangeEq.closed Y = true := by
  obtain ⟨N, ok, r, a, hi, hr⟩ := realize_subset d M h
  let R := d.rep.give d.repTy N r
  let Y := d.second.give d.absTy R a
  have red : Y.reduct d.inclusion = N := by
    change (Y.reduct (d.second.inclusion _)).reduct (d.rep.inclusion _) = N
    rw [show Y.reduct _ = R from d.second.reduct_give R _ a]
    exact d.rep.reduct_give N _ r
  have rep : d.repr.closed Y = r := (map_give d.second R _ a).trans (d.rep.ref_give N _ r)
  have abs : d.abstr.closed Y = a := d.second.ref_give R _ a
  have pred : d.pred.closed (Y.reduct d.inclusion) = d.pred.closed N :=
    eq_of_heq (closed_heq d.pred red)
  refine ⟨Y, red.symm ▸ ok, (inverse_iff d Y).2 ?_, (range_iff d Y).2 ?_⟩
  · rw [rep, abs]; exact hi
  · rw [rep, abs, pred]; exact hr

theorem expands_iff (M : Model S) :
    (∃ Y : Model d.target, M.AgreeOutside d.key (Y.reduct d.inclusion) ∧
      d.inverse.closed Y = true ∧ d.rangeEq.closed Y = true) ↔ ∃ y, d.pred.closed M y = true := by
  refine ⟨?_, expand d M⟩
  rintro ⟨Y, ok, hi, hr⟩
  have e := ok.1.value_eq d.base (Bool.and_eq_true_iff.mp (d.pred.avoids_type d.prior)).1
  exact (exists_eq e (ok.closed d.pred d.prior)).2 (necessary d Y hi hr)

theorem conservative (E : Set (Sentence S)) (safe : ∀ e ∈ E, e.avoids d.key)
    (wit : d.Admissible E) (p : Sentence S) (old : p.avoids d.key) :
    (room d.target).Entails (d.presentation E).axioms (p.map d.inclusion) ↔
      (room S).Entails E p := by
  let c := corridor d.inclusion
  constructor
  · intro h ⟨M⟩ hm
    obtain ⟨Y, agree, hi, hr⟩ := expand d M (wit M hm)
    have same (t : Sentence S) (ht : t.avoids d.key) :
        (room d.target).Sat (.mk Y) (t.map d.inclusion) ↔ t.closed M = true :=
      (c.sat (.mk Y) t).trans (iff_of_eq (congrArg (· = true) (eq_of_heq (agree.closed t ht)).symm))
    apply (same p old).1
    apply h (.mk Y)
    rintro _ (⟨t, ht, rfl⟩ | rfl | rfl)
    · exact (same t (safe t ht)).2 (hm t ht)
    · exact hi
    · exact hr
  · exact fun h N hn => c.entails_map h N (fun t ht => hn t (.inl ht))

end Silmaril.Proofs.Logic.HOL4.TypeDefinition
