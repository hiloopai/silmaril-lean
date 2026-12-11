module

public import Silmaril.Logic.Lem.Library.Word.Representation

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs

open Core Elaboration Representation Silmaril.Logic.Lem.Datatype.Adapter

theorem exports {P : Prepared} {v : World} {ds} {S : Schema}
    (src : Declared P v S.header.modulePath ds)
    (names : (Silmaril.Logic.Lem.Datatype.Source.inductives ds).map (·.name.val) = S.header.names)
    (same : UniqueAt P S) :
    ∃ h : S.group.Realizes v.types,
      ∀ i c x, (S.group.body i).constructorName c = some x → Exports v.frame h i c x := by
  obtain ⟨s, path, a, _, meaning⟩ := src
  cases a with
  | indexed a =>
    exact (same.2 _ a.allocated (by rw [← a.same]; exact path) (by rw [← a.same]; exact names)).elim
  | regular a =>
    obtain ⟨h, hc⟩ := meaning
    have eq : schema a.batch = S := a.same.trans (same.1 _ a.allocated
      (by rw [← a.same]; exact path) (by rw [← a.same]; exact names))
    rw [← eq]
    exact ⟨h, hc⟩

theorem constructor {P : Prepared} {v : World} {ds}
    (src : Declared P v ["Word"] ds)
    (names : (Silmaril.Logic.Lem.Datatype.Source.inductives ds).map (·.name.val) = ["bitSequence"])
    (shape : Recognized P) (hd : v.types = P.types) :
    letI := v.types
    let g := group shape.old shape.mem
    let h := (congrArg (maybeGroup shape.prior).Realizes hd).mpr shape.maybeLaw
    ∃ (z : v.frag.Const (scheme g (0 : Fin 1) (0 : Fin 1))) (law : g.Realizes v.types),
      v.lookup ["Word", "BitSeq"] = some ⟨_, z⟩ ∧ ∀ x,
        (equiv h law).symm (Curried.uncurry Fin.elim0 _ _ (v.runtime _ z Fin.elim0)
          (arguments h shape.mem x)) = x := by
  let _ := v.types
  obtain ⟨law, hc⟩ := exports src names shape.sequenceSchema
  obtain ⟨z, hz, he⟩ := hc (0 : Fin 1) (0 : Fin 1) "BitSeq" rfl
  refine ⟨z, law, hz, fun x => ?_⟩
  exact (congrArg _ (he _ _)).trans (read_ctor _ law x)

end Silmaril.Logic.Lem.Library.Word.Proofs
