module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Received.Defs

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Received.Proofs
open Core Lem.Reconstruction.Expression
open Elaboration (Component Extension World Namespace)

variable {w z : World} {ctx : Adapter.Context} {ns : Namespace} {ps : List String}

theorem licensed_map {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context)
    (g : Extension w z) :
    Licensed z ns (X := Form w ctx ns ps) (mapped g.hom) (mappedReady g.hom) := by
  subst ctx
  intro q n qs tag ts ok below
  cases tag with
  | pass f v =>
    obtain ⟨recv, us, eq⟩ := ok
    have e := funext eq
    subst ts
    refine .step w g policy _ _ on
      (i.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.reference w on i.notes (v.rule recv) (us 0))) ?_
    exact List.forall_mem_singleton.mpr (below 0)

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready := by
  intro q n qs tag ts ok below
  have h := licensed_map i on hs (Extension.id w) tag ts
    ⟨ok, ts, fun j => Term.map_id (ts j)⟩ below
  cases tag with
  | pass f v =>
    change Elaboration.Lowers w ns ps _ _ _ _
      ((ts 0).app ((v.ref.dicts.code w.data).map (Hom.id _))).erase at h
    rw [Term.map_id] at h
    exact h

end Silmaril.Logic.Lem.Classes.Reconstruction.Received.Proofs
