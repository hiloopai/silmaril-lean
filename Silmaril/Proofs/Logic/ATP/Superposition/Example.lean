module

public import Silmaril.Logic.ATP.Superposition.Example.Defs
import Silmaril.Logic.ATP.Superposition.Thms
import Silmaril.Logic.ATP.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ATP.Superposition.Example

open Silmaril.Consequence Silmaril.Logic.Institution Silmaril.Logic.Institution.Examples
open Silmaril.Logic.ATP.Superposition Silmaril.Logic.ATP.Superposition.Example

private theorem inference :
    Step gt .intoDisequality [unitEquality, disequality] reflexiveDisequality := by
  have unary (t : GroundTerm signature ()) :
      Function.update (fun _ : Fin 1 => a) 0 t = fun _ => t :=
    Function.update_eq_const_of_subsingleton 0 t _
  have step := Step.intoDisequality (gt := gt) Op.f 0 (fun _ => a) (f x) x (f a)
    (fun _ => a) (by unfold gt; decide) (by unfold gt; decide)
  change Step gt .intoDisequality
    [unitEquality, ground [.neg (.eq (.app Op.f (Function.update (fun _ => a) 0 (f a))) (f a))]]
    (ground [.neg (.eq (.app Op.f (Function.update (fun _ => a) 0 a)) (f a))]) at step
  simpa only [unary, disequality, reflexiveDisequality, f] using step

theorem lines_valid :
    (calculus gt).LinesValid [unitEquality, disequality] [] lines := by
  refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, trivial⟩
  · exact ⟨[unitEquality, disequality], rfl, inference⟩
  · exact ⟨[reflexiveDisequality], rfl, .equalityResolution (f a)⟩

theorem problem_valid : problem.Valid := by
  let neg : (FOL.institution.obj presentation.sig).Sen → (FOL.institution.obj presentation.sig).Sen :=
    fun φ => ⟨φ.ctx, .not φ.formula⟩
  refine problem.valid_of_refutation (neg := neg) ?_ ?_
  · intro M h
    exact h
  rintro ⟨M, hM⟩
  change FOL.Structure signature at M
  have h₁ : (universalClosure identity).Holds M :=
    hM _ (Set.mem_insert_of_mem _ (Or.inr List.mem_cons_self))
  have h₂ : (universalClosure counterexample).Holds M := hM _ (Set.mem_insert _ _)
  have hu : unitEquality.Holds M := (decode_holds_closed M identity rfl).mp h₁
  have hd : disequality.Holds M := (decode_holds_closed M counterexample rfl).mp h₂
  have derived : (calculus gt).linearDerives [unitEquality, disequality] (ground []) :=
    ⟨lines, lines_valid, rfl⟩
  have hEmpty := linearDerives_sound derived M (fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hu
    · obtain rfl := List.mem_singleton.mp hc
      exact hd)
  obtain ⟨l, hl, _⟩ := hEmpty (fun j => j.elim0)
  exact List.not_mem_nil hl

end Silmaril.Proofs.Logic.ATP.Superposition.Example
