module

import Silmaril.Logic.Institution.Specification.Logic.Thms
import Silmaril.Logic.Institution.Examples.Propositional
import Silmaril.Logic.Institution.Metatheory.HOL

/-! The propositional examples use satisfaction alone. The HOL Light example
uses a kernel derivation over presentation axioms. The refutation is a proof
that a particular model class is empty, with no decision procedure as input. -/

namespace Silmaril.Logic.Institution.Specification.Examples

open CategoryTheory

section Propositional

open Institution.Examples.PL

private def source : Spec institution := ⟨Unit, {.var ()}⟩

private def target : Spec institution := ⟨Bool, {.and (.var true) (.var false)}⟩

-- Renaming sends the source atom to a consequence of the conjunction in the target.
private def rename : source ⟶ target :=
  ⟨TypeCat.ofHom (fun _ => true), by
    intro φ hφ M hM
    change φ = .var () at hφ
    subst φ
    exact (hM _ (Set.mem_singleton _)).1⟩

example : ((Spec.institution institution).obj target).Satisfiable ∅ := by
  apply (Spec.satisfiable_iff target ∅).mpr
  refine ⟨ULift.up (fun _ => True), ?_⟩
  rintro φ (hφ | hφ)
  · have h : φ = .and (.var true) (.var false) := hφ
    subst φ
    exact ⟨trivial, trivial⟩
  · exact (Set.notMem_empty φ hφ).elim

example : ((Spec.institution institution).obj target).Unsatisfiable {.imp (.var true) .bot} := by
  apply (Spec.unsatisfiable_iff target _).mpr
  rintro ⟨M, hM⟩
  have ht : (Model.val M) true := (hM _ (Or.inl (Set.mem_singleton _))).1
  exact hM _ (Or.inr (Set.mem_singleton _)) ht

example (M : ((Spec.institution institution).obj target).Mod) :
    ((Spec.institution institution).obj target).Sat M (.var true) ↔
      ((Spec.institution institution).obj source).Sat
        (((Spec.institution institution).map rename).mod.obj M) (.var ()) :=
  ((Spec.institution institution).map rename).sat M (.var ())

end Propositional

section HOL

open Metatheory Metatheory.HOL Silmaril.Logic.HOLLight

private def boolConstant : Scheme := ⟨0, .bool⟩
private def base : HolSig := ⟨⟨[], [boolConstant, boolConstant]⟩⟩

private def p : Tm := .const (.user 0 [])
private def q : Tm := .const (.user 1 [])
private theorem hp : HasType base.sig [] p .bool :=
  .const (.user (s := boolConstant) rfl ⟨trivial, trivial⟩ rfl (by simp))
private theorem hq : HasType base.sig [] q .bool :=
  .const (.user (s := boolConstant) rfl ⟨trivial, trivial⟩ rfl (by simp))

private def premise : Seq base := Seq.closed p hp
private def equation : Seq base := Seq.closed (.equal .bool p q) (HasType.equal trivial hp hq)
private def goal : Seq base := Seq.closed q hq

private def background : Presentation logic.{0}.I := ⟨base, {premise, equation}⟩

private theorem derivation : logic.{0}.onPresentations.Derives background ∅ goal := by
  apply (LogicalSystem.onPresentations_derives_iff background ∅ goal).mpr
  right
  let T : HOLLight.Theory := [p, .equal .bool p q]
  refine ⟨T, ?_, ?_⟩
  · intro a ha
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · exact ⟨premise, Or.inl (Or.inl rfl), rfl, ha.symm⟩
    · exact ⟨equation, Or.inl (Or.inr rfl), rfl, ha.symm⟩
  · change Derives base.sig T ∅ q
    simpa using Derives.eqMp
      (Derives.axiom (theory := T) (by simp [T]) (HasType.equal trivial hp hq))
      (Derives.axiom (by simp [T]) hp)

example : ((Spec.institution inst.{0}).obj ((Spec.ofPresentation inst.{0}).obj background)).Entails
    ∅ goal :=
  LogicalSystem.onPresentations_sound logic_sound background ∅ goal derivation

end HOL

end Silmaril.Logic.Institution.Specification.Examples
