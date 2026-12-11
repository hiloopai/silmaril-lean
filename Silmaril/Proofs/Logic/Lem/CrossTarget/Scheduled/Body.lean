module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Check
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Shadow
import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.Shadow
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.View

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
open Core Elaboration
variable {w v : World} {k : Key} {s : Scheme} {b : Body w.frag s}
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {a : Origin d k}

public theorem stored_map (f : Extension w v) (h : Stored w k b) : Stored v k (b.map f.hom) := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨r, hr, eq⟩ := f.body c hc
  exact ⟨r, hr, eq.trans (congrArg (Expansion.map f.hom) he)⟩

public theorem stored_value (h : Stored w k b) {c : w.frag.Const s} (hc : w.lookup k = some ⟨s, c⟩)
    {D} (hd : w.types = D) :
    w.runtimeAt hd s c = @Term.value _ D _ _ (w.runtimeAt hd) b := by
  cases hd
  obtain ⟨⟨u, y, hy, body, hv⟩, _, eq⟩ := h
  cases Option.some.inj (hy.symm.trans hc)
  cases eq
  exact funext hv

public theorem stored (o : Original a) : Stored d.world k o.transported := by
  change Stored d.world k (o.body.term.map (a.site.install.extension.hom.comp a.site.suffix.hom))
  rw [Term.map_comp]
  exact stored_map _ o.stored

public theorem value (o : Original a) :
    letI := a.site.before.types
    d.world.runtimeAt a.site.through.types_eq _ a.final = o.body.term.value a.site.before.runtime := by
  let _ := a.site.before.types
  have eq := stored_value (stored o) (a.site.suffix.lookup a.found) a.site.through.types_eq
  refine eq.trans (funext fun δ => ?_)
  simp only [Original.transported, Term.value, Term.eval_map, Extension.runtime_reduct]

public theorem meaning {x : Input a} {hr hd fuel} (r : Reading x w hr hd fuel) :
    letI := w.types
    x.Meaning w hr r.mixed (r.term.value w.runtime) := by
  let _ := w.types
  obtain ⟨m, term, checked⟩ := r
  cases checked with
  | direct h _ =>
    obtain ⟨B, u, table, adm, hv⟩ := h.denotes (by rw [hr]; rfl)
    exact ⟨B, u, table, adm, fun δ ds v =>
      ⟨fun h => h.unique (hv δ ds), fun eq => eq.symm ▸ hv δ ds⟩⟩
  | mixed h table _ _ =>
    exact ⟨table, _, _, h.1, h.2, fun δ ds => Classes.eval_abstractArgs w.runtime δ _ _ ds⟩

private theorem at_types {D} (hd : w.types = D) {c : Body w.frag s}
    (h : @Term.value _ w.types _ _ w.runtime b = @Term.value _ w.types _ _ w.runtime c) :
    @Term.value _ D _ _ (w.runtimeAt hd) b = @Term.value _ D _ _ (w.runtimeAt hd) c := by
  cases hd
  exact h

public theorem confirmed (o : Original a) (r : o.Updated) {passes keep} (h : (o.compare? r passes keep).isSome) :
    o.source.Meaning a.site.updated a.site.rules r.mixed (d.world.runtimeAt a.site.through.types_eq _ a.final) := by
  have eq := at_types a.site.through.types_eq ((o.compare? r passes keep).get h).down
  have hc := stored_value (stored o) (a.site.suffix.lookup a.found) a.site.through.types_eq
  exact (hc.trans eq).symm ▸ meaning r

public theorem fresh (a : Origin d k) : a.site.before.lookup k = none := by
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp a.publishes
  have h := a.site.provided
  simp only [Publication.provided, Bool.and_eq_true] at h
  have hval := List.all_eq_true.mp h.1.1 x hx
  have empty := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hval).1
  exact (congrArg a.site.before.lookup eq.symm).trans empty

public theorem mixed (o : Original a) (m : o.body.mixed = true) :
    Classes.Adapter.Realizes a.site.before a.site.scope a.site.decl a.site.prior
      d.world a.site.through.types_eq a.site.pub (.definition k a.q) := by
  let x := o.source
  have law := meaning o.body
  rw [← value o, m] at law
  obtain ⟨_, u, c, hc, lowered, eval⟩ := law
  have dest := Classes.Adapter.Destination.value (w := a.site.before) x.name x.rhs x.params a.q
    x.source x.ordinary x.signature
  rw [x.key, ← x.pub] at dest
  exact .value u a.final dest a.valid hc lowered (a.site.suffix.lookup a.found) eval

open Classes

public theorem typedDenotes (o : Original a) (direct : o.body.mixed = false) {ys}
    (final : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys) :
    letI := a.site.before.types
    let f := a.site.through.hom
    let N := d.world.runtimeAt a.site.through.types_eq
    ∃ (B : Backend a.site.before.frag) (u : Classes.Body (Classes.source a.site.before.frag) a.q.plain),
      Classes.Adapter.Installed a.site.before a.site.prior.context.factories B.instances ∧
      Classes.Adapter.Admitted a.site.before a.site.prior.context a.site.scope.visible o.source.rhs o.source.spec B a.q u ∧
      ∀ (δ : TyEnv a.q.plain.arity) (ds : Env δ (a.q.domains Ty.param)),
        let v := Curried.uncurry δ (a.q.domains Ty.param) a.q.plain.body (N _ a.final δ) ds
        Denotes a.site.before.runtime B.instances δ (a.q.arguments ds) u (fun i => i.elim0) v ∧
        (¬ ShadowedUse (B.instances.map (Classes.Entry.map f)) ys (u.map (Symbol.map f)) →
          ∀ x, Denotes N ys δ (a.q.arguments ds) (u.map (Symbol.map f)) (fun i => i.elim0) x ↔ x = v) := by
  let _ := a.site.before.types
  have original := meaning o.body
  rw [← value o, direct] at original
  obtain ⟨B, u, table, adm, law⟩ := original
  refine ⟨B, u, table, adm, fun δ ds => ?_⟩
  have old := (law δ ds _).mpr rfl
  refine ⟨old, fun safe x => ?_⟩
  obtain ⟨zs, rfl⟩ := factories a.site table final
  have retained := (retains_iff _ zs _).mpr safe
  rw [← a.site.through.runtime_reduct] at old
  have fresh := Denotes.transport _ _ old retained
  exact ⟨fun h => h.unique fresh, fun h => h.symm ▸ fresh⟩

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
