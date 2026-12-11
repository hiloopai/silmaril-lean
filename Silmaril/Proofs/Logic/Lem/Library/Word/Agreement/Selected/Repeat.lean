module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Source

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
open Core Elaboration Recursion
variable {s : Scope} {t : Surface.Target} {ts : Surface.Targets} {b : Source.Binding} {a : String}


theorem replicate {ss sp p} (d : Lem.Standard.Linked t ss)
    (job : Job.install s ⟨sp, .value (.recursive ts [b])⟩ p ∈ d.development.files.jobs)
    (pending : s.pending.lookup (Source.name b) = some ⟨[a], NatMatch.Kind.repeat.type⟩) :
    ∃ c : d.development.world.frag.Const ⟨1,NatMatch.Kind.repeat.type⟩, d.development.world.lookup (s.key (Source.name b)) = some ⟨_,c⟩ ∧
      d.development.world.runtime _ c = fun (δ : TyEnv 1) => @List.replicate (δ 0).carrier := by
  obtain ⟨_,_,w,_,_,_,u,h,c,_,found,eq⟩ := NatMatch.standard (k := .repeat) d job pending
  let v := d.development.world.frame
  have tr {D : TypeModel} (e : v.types = D) : v.runtimeAt e _ c = v.runtime _ c := by cases e; rfl
  cases u
  exact ⟨c,found,(tr h).symm.trans (funext fun δ => (eq δ).1)⟩

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
