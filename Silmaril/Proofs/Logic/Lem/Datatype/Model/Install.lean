module

public import Silmaril.Logic.Lem.Datatype.Model.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs
open Core

variable {H : Header} {G : Group H} (ok : G.Checked) (I : TypeModel)

theorem install_at (i : H.Index) : (ok.install I).interpret (H.head i) = ok.meaning I i := by
  have aux (js : List H.Index) (mem : i ∈ js) :
      (js.foldr (fun j J => J.bind (H.head j) (ok.meaning I j)) I).interpret (H.head i) =
        ok.meaning I i := by
    induction js with
    | nil => simp at mem
    | cons j js ih =>
      rw [List.foldr_cons]
      by_cases e : j = i
      · subst j; exact TypeModel.bind_self ..
      · rw [TypeModel.bind_other _ (fun he => e (ok.distinct j i he))]
        exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
  exact aux _ (List.mem_finRange i)

theorem install_other (c : TypeCtor) (fresh : ∀ i, H.head i ≠ c) :
    (ok.install I).interpret c = I.interpret c := by
  have aux (js : List H.Index) :
      (js.foldr (fun j J => J.bind (H.head j) (ok.meaning I j)) I).interpret c =
        I.interpret c := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [List.foldr_cons, TypeModel.bind_other _ (fresh j), ih]
  exact aux _

end Silmaril.Logic.Lem.Datatype.Group.Proofs
