module

public import Silmaril.Logic.Milawa.Level3.ListBuilders.Defs

public section

namespace Silmaril.Milawa.Level3.ListBuilders.Proofs

open Formula (por)

private theorem disjoinedArgs_eq_some {p : Formula} {premises args : List Formula} :
    disjoinedArgs p premises = some args ↔ premises = args.map (por p) := by
  induction premises generalizing args with
  | nil => cases args <;> simp [disjoinedArgs]
  | cons child rest ih =>
    cases child with
    | pequal | pnot => cases args <;> simp [disjoinedArgs]
    | por lhs rhs =>
      by_cases sameLeft : lhs = p
      · subst lhs
        cases args with
        | nil => simp [disjoinedArgs]
        | cons a as =>
          cases tailEq : disjoinedArgs p rest with
          | none =>
            have noMatch : rest ≠ as.map (por p) := by
              intro eq
              have h := ih.mpr eq
              simp [tailEq] at h
            simp [disjoinedArgs, tailEq, noMatch]
          | some args =>
            have tails : args = as ↔ rest = as.map (por p) := by
              simpa only [tailEq, Option.some.injEq] using (ih (args := as))
            simp [disjoinedArgs, tailEq, tails]
      · cases args <;> simp [disjoinedArgs, sameLeft]

theorem sourceOk_iff (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) :
    sourceOk ctx method claim premises extras = true ↔ SourceGuard ctx method claim premises extras := by
  constructor
  · intro accepted
    unfold sourceOk at accepted
    split at accepted
    · rename_i base args
      have h := of_decide_eq_true accepted
      subst base
      exact .modusPonensList _ _
    · rename_i p claim q base premises
      obtain ⟨sameLeft, matched⟩ := Bool.and_eq_true_iff.mp accepted
      have h := of_decide_eq_true sameLeft
      subst q
      cases argsEq : disjoinedArgs p premises with
      | none => simp [argsEq, Option.any] at matched
      | some args =>
        have baseEq : base = negatedChain args claim := by
          simpa [argsEq, Option.any] using matched
        rw [(disjoinedArgs_eq_some.mp argsEq)]
        subst base
        exact .disjoinedModusPonensList _ _ _
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨⟨wf, subset⟩, rfl, rfl⟩ := accepted
      exact .genericSubset wf subset
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨wf, member, rfl⟩ := accepted
      exact .multiAssocExpansion wf member
    · contradiction
  · intro guard
    cases guard with
    | modusPonensList => simp [sourceOk, Level1.Method.ofName]
    | disjoinedModusPonensList p claim args =>
      have h := disjoinedArgs_eq_some.mpr (rfl : args.map (por p) = _)
      simp [sourceOk, Level1.Method.ofName, h, Option.any]
    | @genericSubset a b as bs wf subset =>
      have tailWf : ∀ f ∈ bs, f.wellFormed ctx.hasArity = true :=
        fun f mem => wf f (List.mem_cons_of_mem _ mem)
      have headMember := List.mem_cons.mp (subset a List.mem_cons_self)
      have tailMember : ∀ f ∈ as, f = b ∨ f ∈ bs :=
        fun f mem => List.mem_cons.mp (subset f (List.mem_cons_of_mem _ mem))
      simp [sourceOk, Level1.Method.ofName, List.all_eq_true, wf, headMember]
      exact ⟨tailWf, tailMember⟩
    | @multiAssocExpansion a p b bs wf member =>
      have tailWf : ∀ f ∈ bs, f.wellFormed ctx.hasArity = true :=
        fun f mem => wf f (List.mem_cons_of_mem _ mem)
      simpa [sourceOk, Level1.Method.ofName, List.all_eq_true, wf, member] using tailWf

end Silmaril.Milawa.Level3.ListBuilders.Proofs
