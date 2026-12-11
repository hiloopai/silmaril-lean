module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Defs

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected
open Core Elaboration CrossTarget Directives
variable {l r : World}

namespace Proofs

private theorem preferred {D} (e : r.types = D) :
    @Inline.Rules.Agrees _ D (Refactoring.Imports.preferred r) (r.runtimeAt e) := by
  cases e; exact Refactoring.Imports.preferred_agrees r

private theorem null_agrees (types : l.types = r.types) :
    letI := l.types
    (nullRules l r).Agrees (l.runtime.sum (r.runtimeAt types.symm)) := by
  let _ := l.types
  rintro s (a|b) t ht
  · cases ht
  · simp only [nullRules] at ht
    split_ifs at ht
    · obtain ⟨v, eq, rfl⟩ := Option.map_eq_some_iff.mp ht
      funext δ
      rw [Term.value, Term.eval_map]
      exact congrFun (preferred types.symm _ _ _ eq) δ

theorem null_aligned (types : l.types = r.types) (ps : List (Compound.Pair l r))
    (p : Sentence l.frag) (q : Sentence r.frag)
    (eq : nullForm l r (p.map (Compound.rename ps)) = nullForm l r (q.map Hom.right)) :
    Compound.Aligned types p q := by
  rcases p with ⟨n,d,Γ,x⟩
  rcases q with ⟨m,e,Δ,y⟩
  dsimp only [nullForm, Sentence.map, Term.close] at eq
  obtain ⟨rfl,rfl,c,t⟩ := Sentence.mk.inj eq
  cases eq_of_heq c
  refine .intro ?_
  let _ := l.types
  intro δ ρ
  let M := l.runtime.sum (r.runtimeAt types.symm)
  have h := congrArg (fun u : Term _ Γ .bool => u.eval M δ ρ) (eq_of_heq t)
  rw [Linker.eval_beta, Linker.eval_beta, Inline.eval_rules M δ _ (null_agrees types),
    Inline.eval_rules M δ _ (null_agrees types), Term.eval_map, Term.eval_map, Compound.rename_eq ps types] at h
  exact h

end Proofs
end Silmaril.Logic.Lem.Library.Word.Agreement.Selected
