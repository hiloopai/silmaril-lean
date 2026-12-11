module

public import Silmaril.Logic.Lem.Datatype.Model.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Proofs
open Core

variable {k : Nat} (I : TypeModel) (cs : Fin k → TypeCtor) (meaning : ∀ i, (cs i).Meaning)

theorem bindHeads_at (distinct : Function.Injective cs) (i : Fin k) : (bindHeads I cs meaning).interpret (cs i) = meaning i := by
  have aux (js : List (Fin k)) (mem : i ∈ js) :
      (js.foldr (fun j J => J.bind (cs j) (meaning j)) I).interpret (cs i) =
        meaning i := by
    induction js with
    | nil => simp at mem
    | cons j js ih =>
      rw [List.foldr_cons]
      by_cases e : j = i
      · subst j; exact TypeModel.bind_self ..
      · rw [TypeModel.bind_other _ (fun he => e (distinct he))]
        exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
  exact aux _ (List.mem_finRange i)

theorem bindHeads_other (c : TypeCtor) (fresh : ∀ i, cs i ≠ c) :
    (bindHeads I cs meaning).interpret c = I.interpret c := by
  have aux (js : List (Fin k)) :
      (js.foldr (fun j J => J.bind (cs j) (meaning j)) I).interpret c =
        I.interpret c := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [List.foldr_cons, TypeModel.bind_other _ (fresh j), ih]
  exact aux _

end Silmaril.Logic.Lem.Datatype.Proofs
