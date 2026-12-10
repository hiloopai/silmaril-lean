module

public import Silmaril.Logic.Isabelle.Logics.Ground.Thms

@[expose] public section

/-! A two-rule calculus for even numbers. The semantic test distinguishes
judgments at the same signature using the same interpretation. -/

namespace Silmaril.Logic.Isabelle.Logics.Ground.Examples

open Silmaril.Consequence

inductive Step : List Nat → Nat → Prop where
  | zero : Step [] 0
  | advance (n : Nat) : Step [n] (n + 2)

def system : DerivationSystem Nat := ⟨Unit, fun _ => Step⟩
def code : Nat ↪ Nat := Function.Embedding.refl Nat

theorem locallySound : system.LocallySound (fun (_ : Unit) n => n % 2 = 0) := by
  intro _ _ _ _ h hp
  cases h with
  | zero => rfl
  | advance n => exact (Nat.add_mod_right n 2).trans (hp n (.head _))

theorem native_two : system.derives [] 2 :=
  ⟨.infer () 2 [.infer () 0 []], .infer (.advance 0)
    (List.forall_mem_singleton.mpr (.infer .zero (by simp))), rfl⟩

theorem native_not_one : ¬ system.derives [] 1 :=
  fun d => Nat.one_ne_zero (DerivationSystem.derives_soundFor locallySound _ _ d () (fun _ hm => (List.not_mem_nil hm).elim))

theorem pure_two : (logic.{0} (axioms system code)).Derives signature ∅ (sentence code 2) :=
  (derives_empty_iff system code 2).mp native_two

theorem semantic_not_one :
    sentence code 1 ∉ (Institution.AxiomFamily.semanticClosure Pure.inst.{0} (axioms system code)).obj signature :=
  fun h => native_not_one ((mem_semanticClosure system code 1).mp h)

example : axioms system code ≠ ⊥ :=
  rules_ne_bot (sentence code) (D := system) (r := ()) Step.zero

example : ((rooms.{0} (axioms system code)).obj signature).Sat
    (expand system code (theoryOf locallySound ())) (sentence code 4) :=
  (concrete_iff code locallySound () 4).mpr rfl

end Silmaril.Logic.Isabelle.Logics.Ground.Examples
