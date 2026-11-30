module

import Silmaril.Semantics.PureCallEvidence.Thms

namespace Silmaril.Proofs.Semantics.PureCallEvidence.Examples

open Silmaril.Semantics.PureCallEvidence

private def binding (mallocContract : String) : Binding String String where
  operation s :=
    ⟨s, if s = "free" then "word8 → unit" else "word8 → word8",
      if s = "inc" then [] else [s], if s = "malloc" then mallocContract else "v1_contract", s⟩
  name_eq _ := rfl
  input _ := BitVec 8
  output s := if s = "free" then Unit else BitVec 8
  covered := {"inc"}
  malloc := "malloc"
  free := "free"
  distinct := by decide
  malloc_effects := by
    change (["malloc"] : List String) ≠ []
    decide
  free_effects := by
    change (["free"] : List String) ≠ []
    decide
  pure_effects s hs := by
    have eq : s = "inc" := hs
    subst s
    rfl

private abbrev wordBinding := binding "v1_contract"

private def inc : wordBinding.Pure := ⟨"inc", rfl⟩

private def wordDefinition (f : BitVec 8 → BitVec 8) : wordBinding.Interpretation := fun s arg => by
  have eq : s.val = "inc" := s.property
  change (if s.val = "free" then Unit else BitVec 8)
  rw [eq, ite_eq_right (by decide : "inc" ≠ "free")]
  exact f arg

private def increment := wordDefinition (· + 1)

private def fact (arg result : BitVec 8) : wordBinding.Fact := ⟨inc, arg, result⟩

private def first : Set wordBinding.Fact := {fact 3 4}
private def second : Set wordBinding.Fact := {fact 4 5}

/-- An abstract open allocation reply supplies either word, with no heap state. -/
private def replies : OpenReplies wordBinding where
  malloc := {p : BitVec 8 × BitVec 8 | p.1 = 0 ∧ (p.2 = 3 ∨ p.2 = 4)}
  free := ∅

private def single : Program wordBinding (BitVec 8) := .pureCall inc (3 : BitVec 8) .ret

private theorem singleton_agrees {arg result : BitVec 8} (eq : arg + 1 = result) :
    wordBinding.Agrees {fact arg result} increment := by
  intro f hf
  have recorded : f = fact arg result := hf
  subst f
  exact eq

theorem pure_call_from_pair : (single, 4) ∈ execute replies first := by
  refine ⟨[fact 3 4], ?_, by simp [first]⟩
  exact Supports.pureCall (s := inc) (reply := (4 : BitVec 8)) (.ret 4)

theorem pure_call_from_definition :
    (single, 4) ∈ execute replies (wordBinding.graph increment {inc}) := by
  refine (callPaths replies).accepts_mono (a := first) ?_ pure_call_from_pair
  intro f hf
  have eq : f = fact 3 4 := hf
  subst f
  exact ⟨rfl, rfl⟩

theorem pure_call_concrete : (single, 4) ∈ concrete replies increment :=
  execute_soundOn (singleton_agrees (arg := 3) (result := 4) rfl) ⊤
    ⟨trivial, pure_call_from_pair⟩

private def chain : Program wordBinding (BitVec 8) :=
  .pureCall inc (3 : BitVec 8) fun _ => .pureCall inc (4 : BitVec 8) .ret

private theorem chain_requires {facts : Set wordBinding.Fact}
    (accepted : (chain, 5) ∈ execute replies facts) :
    (∃ a, fact 3 a ∈ facts) ∧ (∃ b, fact 4 b ∈ facts) := by
  obtain ⟨_, path, included⟩ := accepted
  change Supports replies chain 5 _ at path
  unfold chain at path
  cases path with
  | pureCall rest =>
    cases rest with
    | pureCall _ =>
      exact ⟨⟨_, included _ List.mem_cons_self⟩,
        ⟨_, included _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩

/-- Separate tables supply the two premises of the same path. -/
theorem binary_join_counterexample :
    (chain, 5) ∈ execute replies (first ⊔ second) ∧
      (chain, 5) ∉ execute replies first ⊔ execute replies second := by
  refine ⟨⟨[fact 3 4, fact 4 5], ?_, ?_⟩, ?_⟩
  · apply Supports.pureCall (s := inc) (reply := (4 : BitVec 8))
    exact Supports.pureCall (s := inc) (reply := (5 : BitVec 8)) (.ret 5)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    exact hf.imp (fun h => h) (fun h => h)
  · rintro (left | right)
    · obtain ⟨_, eq⟩ := (chain_requires left).2
      exact (by decide : (4 : BitVec 8) ≠ 3)
        (congrArg (fun f : wordBinding.Fact => f.arg) (Set.mem_singleton_iff.mp eq))
    · obtain ⟨_, eq⟩ := (chain_requires right).1
      exact (by decide : (3 : BitVec 8) ≠ 4)
        (congrArg (fun f : wordBinding.Fact => f.arg) (Set.mem_singleton_iff.mp eq))

private def constantAfterCall : Program wordBinding (BitVec 8) :=
  .malloc (0 : BitVec 8) fun reply => .pureCall inc reply fun _ => .ret 7

private theorem constant_path (arg result : BitVec 8) (allowed : arg = 3 ∨ arg = 4) :
    Supports replies constantAfterCall 7 [fact arg result] := by
  have openReply : ((0 : BitVec 8), arg) ∈ replies.malloc := ⟨rfl, allowed⟩
  apply Supports.malloc openReply
  exact Supports.pureCall (s := inc) (reply := result) (.ret 7)

/-- The effect reply selects different supported paths to the same result.
Both pure facts agree with the increment interpretation. -/
theorem binary_meet_counterexample :
    wordBinding.Agrees (first ⊔ second) increment ∧
      (constantAfterCall, 7) ∈ execute replies first ⊓ execute replies second ∧
      (constantAfterCall, 7) ∉ execute replies (first ⊓ second) := by
  refine ⟨?_, ⟨⟨[fact 3 4], constant_path 3 4 (Or.inl rfl), by simp [first]⟩,
    ⟨[fact 4 5], constant_path 4 5 (Or.inr rfl), by simp [second]⟩⟩, ?_⟩
  · rintro f (left | right)
    · exact singleton_agrees (arg := 3) (result := 4) rfl f left
    · exact singleton_agrees (arg := 4) (result := 5) rfl f right
  · rintro ⟨_, path, included⟩
    change Supports replies constantAfterCall 7 _ at path
    unfold constantAfterCall at path
    cases path with
    | malloc _ rest =>
      cases rest with
      | pureCall _ =>
        obtain ⟨left, right⟩ := included _ List.mem_cons_self
        have eq : fact 3 4 = fact 4 5 :=
          (Set.mem_singleton_iff.mp left).symm.trans (Set.mem_singleton_iff.mp right)
        exact (by decide : (3 : BitVec 8) ≠ 4) (congrArg (fun f : wordBinding.Fact => f.arg) eq)

/-- Independently selected definitions can give incompatible replies at one input. -/
theorem conflicting_graphs :
    ¬ ∃ pure, wordBinding.Agrees
      (wordBinding.graph increment {inc} ⊔ wordBinding.graph (wordDefinition id) {inc}) pure := by
  rintro ⟨pure, agree⟩
  have four := agree (fact 3 4) (Or.inl ⟨rfl, rfl⟩)
  have three := agree (fact 3 3) (Or.inr ⟨rfl, rfl⟩)
  exact (by decide : (3 : BitVec 8) ≠ 4) (three.symm.trans four)

theorem changed_contract_rejected : ¬ Nonempty (Reindexing wordBinding (binding "v2_contract")) := by
  rintro ⟨reindex⟩
  have preserved := reindex.operation wordBinding.malloc (Or.inr (Or.inl rfl))
  have contracts := congrArg Silmaril.Semantics.StateOps.Operation.contract preserved
  change (wordBinding.operation wordBinding.malloc).contract =
    ((binding "v2_contract").operation (reindex.symbol wordBinding.malloc)).contract at contracts
  rw [reindex.malloc] at contracts
  exact (by decide : "v1_contract" ≠ "v2_contract") contracts

end Silmaril.Proofs.Semantics.PureCallEvidence.Examples
