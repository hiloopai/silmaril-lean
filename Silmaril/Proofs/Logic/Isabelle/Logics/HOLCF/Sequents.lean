module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Models
public import Silmaril.Logic.Isabelle.Logics.HOL.Thms

public section

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs

open CategoryTheory

universe u

theorem fromNative_not_isIso : ¬ IsIso (show native.{u} ⟶ inst.{u} from fromNative) := by
  intro h
  let : Category.{0} inst.{u}.Sign := inst.{u}.cat
  let f : native.{u} ⟶ inst.{u} := fromNative
  let p : Pure.Sentence signature := ⟨.param 0, trivial⟩
  have he := congrArg (fun g : inst.{u} ⟶ inst.{u} => ((g.ρ.app signature).sen p).val)
    (IsIso.inv_hom_id f)
  exact Logics.HOL.param_not_mem 0 ⟨((inv f).ρ.app signature).sen p, Subtype.ext he⟩

end Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs
