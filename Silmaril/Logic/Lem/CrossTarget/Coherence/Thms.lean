module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Keyed
import Silmaril.Proofs.Logic.Lem.CrossTarget.Coherence.Site
import Silmaril.Proofs.Logic.Lem.CrossTarget.Coherence.Keyed

/-! # Backend re-lookup at the original declaration scope -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence
open Core Classes Elaboration Scheduled
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {a : Origin d k}

/-- Reinterpret the originally admitted typed body in the final signature.
The local condition compares only the values observed at its references.
The installation fixes the lexical scope, globals, scheme and dictionary
arguments. No premise about the retranslation of the whole body is needed. -/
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
          ∀ x, Denotes N ys δ (a.q.arguments ds) (u.map (Symbol.map f)) (fun i => i.elim0) x ↔ x = v) :=
  Proofs.reselect o direct final

section
variable {w : World} {q : Qualified} {rs ts : List (Classes.Entry w.frag)}
    {r : Ref (source w.frag) q.plain.arity} {keys : Keys r}

theorem keyed (hw : w.rules.isSome) (xs : Choices w q rs r keys) (ys : Choices w q ts r keys)
    (eq : letI := w.types
      (Choices.body w q rs r keys xs).value w.runtime = (Choices.body w q ts r keys ys).value w.runtime) :
    KeyedAgreement w q rs ts r keys :=
  Proofs.keyed hw xs ys eq

end

variable (a) (r : Ref (source d.world.frag) a.q.plain.arity) (keys : Keys r)

/-- Indexed matching keeps the unlowered shape at every prerequisite. -/
@[expose] def AtKey : Prop :=
  ∃ xs ys, Classes.Adapter.Installed a.site.before a.site.prior.context.factories xs ∧
    Classes.Adapter.Installed d.world d.finalInventory.context.factories ys ∧
    KeyedAgreement d.world a.q (xs.map (Classes.Entry.map a.site.through.hom)) ys r keys

/-- Supply the type arguments of the original source specialization.
Both tables use that same vector of keys. -/
@[expose] def atKey? (depth := 64) (passes := 2) (keep : List Key := []) : Option (PLift (AtKey a r keys)) := do
  let xs ← Classes.Adapter.load a.site.before a.site.prior.context.factories
  let ys ← Classes.Adapter.load d.world d.finalInventory.context.factories
  let us := xs.val.map (Classes.Entry.map a.site.through.hom)
  let x ← choices? d.world a.q us r keys depth
  let y ← choices? d.world a.q ys.val r keys depth
  have hw : d.world.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  let ⟨eq⟩ ← bodies? d.world hw (Choices.body d.world a.q us r keys x)
    (Choices.body d.world a.q ys.val r keys y) passes keep
  return ⟨xs.val, ys.val, xs.property, ys.property, keyed hw x y eq⟩

end Silmaril.Logic.Lem.CrossTarget.Coherence
