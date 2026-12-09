module

import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence.Thms

namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence.Tests

open Preexec Silmaril.Logic.Smt
open Silmaril.Logic.Smt.Institution (scriptRoom)

-- The empty union has no models, even with an arbitrary background theory.
example {σ : Type} {p : Preexecution σ} (m : Metadata p) (Γ : Set Script) (q : Script) :
    scriptRoom.Entails (insert (script m []) Γ) q := by
  rw [entails_iff]
  simp

-- A single selector observation is preserved for any one-event carrier.
private def zeroSelector : Script :=
  CatSmt.script [(WitnessSmt.name 0, .int)] [WitnessSmt.bin .eq (.var (WitnessSmt.name 0)) (.int 0)]

example {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) (hn : (ids p).length = 1) :
    scriptRoom.Entails (insert (Selected.script m) (∅ : Set Script)) zeroSelector ↔
      ∀ v : Fin k → Bool, scriptRoom.Entails (insert (m.script v) (∅ : Set Script)) zeroSelector := by
  have hq : zeroSelector.decls ⊆ WitnessSmt.declarations (ids p).length := by
    rw [hn]
    change [(WitnessSmt.name 0, Ty.int)] ⊆ _
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact List.mem_ofFn.mpr ⟨⟨0, by decide⟩, rfl⟩
  simpa only [Logic.mem_boolDomain, forall_const] using
    (selected_iff m ∅ zeroSelector (by simp) hq).trans (entails_iff m _ ∅ zeroSelector)

-- No events and one key. A constant integer assignment satisfies the union
-- but cannot serve as a model of the tagged script.
private def p : Preexecution (Fin 1 → Bool) :=
  { initialActions := [], actions := [], po := [], asw := [], addr := [], data := [], ctrl := [] }

private def m : Metadata p :=
  ⟨Fin.elim0, fun _ _ => false,
    ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩⟩

private def ρ : Model := fun _ => .int 0

private theorem union_holds : (script m (Logic.boolDomain 1)).Holds ρ :=
  (holds_iff m _ ρ).mpr ⟨fun _ => false, Logic.mem_boolDomain _, ⟨rfl, rfl⟩⟩

-- Allowing the conclusion to inspect the tag would make reflection false.
example : ¬ scriptRoom.Entails {script m (Logic.boolDomain 1)} (Selected.script m) := by
  intro h
  have ht : (Selected.script m).Holds ρ := h ρ (by
    intro s hs
    change s = script m (Logic.boolDomain 1) at hs
    subst s
    exact union_holds)
  have bad := ((Selected.holds_iff m ρ).mp ht).1 _ (List.mem_ofFn.mpr ⟨0, rfl⟩)
  exact Bool.noConfusion bad

-- A background script can also distinguish the encodings. Requiring an
-- integer at the tag name contradicts the tagged declaration alone.
private def tagInt : Script := CatSmt.script [(Selected.tagName 0, .int)] []
private def impossible : Script := CatSmt.script [] [.bool false]

example : scriptRoom.Entails (insert (Selected.script m) ({tagInt} : Set Script)) impossible ∧
    ¬ scriptRoom.Entails (insert (script m (Logic.boolDomain 1)) ({tagInt} : Set Script)) impossible := by
  constructor
  · intro τ h
    have ht := ((Selected.holds_iff m τ).mp (h _ (Set.mem_insert _ _))).1 _ (List.mem_ofFn.mpr ⟨0, rfl⟩)
    have hi : tagInt.Holds τ := h tagInt (Set.mem_insert_of_mem _ rfl)
    have hx : (τ (Selected.tagName 0)).hasSort .int = true :=
      List.all_eq_true.mp hi.1 (Selected.tagName 0, .int) (List.mem_cons_self)
    change (τ (Selected.tagName 0)).hasSort .bool = true at ht
    cases he : τ (Selected.tagName 0) <;> simp [he, Val.hasSort] at ht hx
  · intro h
    have bad : impossible.Holds ρ := h ρ (by
      intro s hs
      change s = script m (Logic.boolDomain 1) ∨ s = tagInt at hs
      rcases hs with rfl | rfl
      · exact union_holds
      · exact ⟨rfl, rfl⟩)
    exact Bool.noConfusion bad.2

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence.Tests
