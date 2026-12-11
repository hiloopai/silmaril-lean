module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Uses
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence.Proofs
open Core Classes Elaboration Scheduled
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {a : Origin d k}

theorem reselect (o : Original a) (direct : o.body.mixed = false) {ys}
    (final : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys) :
    letI := a.site.before.types
    let f := a.site.through.hom
    let N := d.world.runtimeAt a.site.through.types_eq
    ∃ (B : Backend a.site.before.frag) (u : Classes.Body (source a.site.before.frag) a.q.plain),
      Classes.Adapter.Installed a.site.before a.site.prior.context.factories B.instances ∧
      Classes.Adapter.Admitted a.site.before a.site.prior.context a.site.scope.visible o.source.rhs o.source.spec B a.q u ∧
      ∀ (δ : TyEnv a.q.plain.arity) (ds : Env δ (a.q.domains Ty.param)),
        let v := Curried.uncurry δ (a.q.domains Ty.param) a.q.plain.body (N _ a.final δ) ds
        Denotes a.site.before.runtime B.instances δ (a.q.arguments ds) u (fun i => i.elim0) v ∧
        (OnUses N δ (a.q.arguments ds) (B.instances.map (Classes.Entry.map f)) ys (u.map (Symbol.map f)) →
          ∀ x, Denotes N ys δ (a.q.arguments ds) (u.map (Symbol.map f)) (fun i => i.elim0) x ↔ x = v) := by
  let _ := a.site.before.types
  obtain ⟨B, u, inst, adm, law⟩ := o.typedDenotes direct final
  refine ⟨B, u, inst, adm, fun δ ds => ?_⟩
  have old := (law δ ds).1
  refine ⟨old, fun h x => ?_⟩
  rw [← a.site.through.runtime_reduct] at old
  exact transport a.site.through.hom _ old h x

end Silmaril.Logic.Lem.CrossTarget.Coherence.Proofs
