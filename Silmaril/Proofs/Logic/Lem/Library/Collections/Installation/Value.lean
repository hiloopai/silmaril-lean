module

public import Silmaril.Logic.Lem.Library.Collections.Installation.Defs
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Thms

namespace Silmaril.Logic.Lem.Library.Collections.Installation.Proofs
open Core Elaboration Development

variable {D : TypeModel} {t : Surface.Target} {r : Rules} {lib : Supply D}
    {inc : Component (rules lib t) r D} {cls : Component (Classes.Adapter.rules t) r D}
    {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

public theorem here_along (inc : Component (rules lib t) r D) (f : Extension w v) (hr : w.rules = some r) (hd : w.types = D) :
    letI := D
    (here inc (f.rules_eq.trans hr) (f.types_eq.trans hd)).hom = (here inc hr hd).hom.comp f.hom := by
  induction f with
  | id | add | install | replace | note => cases hd; rfl
  | comp a b ia ib =>
    rw [ib (a.rules_eq.trans hr) (a.types_eq.trans hd), ia hr hd]
    rfl

private theorem value {T : TypeModel} (M : @Model T (fragment lib)) (o : Op) (h : (lib o).isSome) :
    letI := T
    (body lib o h).value M = M _ (.op o h) := by
  let _ := T
  funext δ
  exact eq_of_heq ((Ref.mk (F := fragment lib) o.profile.lower (.op o h) Ty.param).eval_term (Ty.subst_id _) M δ _)

private theorem adds {k q} {b : Body w.frag q} (h : Classes.Reconstruction.Declarations.Added w k q b f) :
    Classes.Reconstruction.Whole.Adds w k q b f := by
  cases h with | mk fresh x => exact .mk fresh (.note (w.extend k q b) x) .one

public theorem admitted (a : Binding inc cls f s d pub) (P : InstallPolicy) (C : Contract w.frag)
    {N : Interpretation v.frag} (h : N ∈ (follow P f C).admitted) : Exports f a.op.slot.key a.slot N := by
  obtain ⟨old, ⟨c, hit⟩, saved⟩ := (adds a.added).stored
  rw [← Term.map_comp] at saved
  refine ⟨c, hit, ?_⟩
  exact (Standard.Denotation.template P f C old hit _ _ saved h _ rfl).trans (value _ a.op a.supplied)

public theorem realized (a : Binding inc cls f s d pub) :
    Realized a.op ((lib a.op).get a.supplied) v.frame := by
  obtain ⟨on, types, o, supplied, _, _, added, _⟩ := a
  cases added with
  | mk fresh x =>
    exact realize lib (here inc on types) o supplied

end Silmaril.Logic.Lem.Library.Collections.Installation.Proofs
