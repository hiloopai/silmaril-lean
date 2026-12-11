module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Signature

/-! # Comparing a field replacement with projection in an allocated record -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement.Field
open Elaboration Core CrossTarget
variable {ss path l dst id xs rhs}

theorem Pair.factories {h : Spine .hol ss} {i : Spine .isabelle ss} (p : Pair h i path l dst id xs rhs) :
    Nonempty (Factories.Table p.val.1.site.world p.val.2.site.world p.val.1.site.info.context.factories) :=
  p.val.1.body.factories p.val.2.body p.property.2.2.2

variable {t} {d : Spine t ss} (b : Body d path l dst id xs rhs)
    {P : Datatype.Adapter.Prepared} (f : Datatype.Adapter.FieldSignature P b.site.scope.visible id)
    {M : @Model P.types (b.site.view [] b.fuel).frag}
    (ops : @Pattern.Includes P.types _ _ M f.active.law.model)

def Body.plain : Elaboration.Body (b.site.view [] b.fuel).frag b.selector.scheme := b.body.term

theorem Body.field_key : b.key = f.active.header.modulePath ++ [f.id.record.label f.id.slot] :=
  Option.some.inj (b.found.symm.trans f.visible)

variable {n m : Nat} (σ : Fin f.head.arity → Ty n)

/-- This is the actual get operation on the slot, not a same-named function. -/
def Body.ref : Ref (b.site.view [] b.fuel).frag n :=
  letI := P.types
  ⟨f.scheme, ops.hom _ (f.active.law.symbol f.id.index Datatype.Adapter.anchor f.id.record.tag (.get f.id.slot)), σ⟩

/-- Test the candidate on the actual receiver, even under open binders.
The other side is projection through the datatype tree isomorphism. -/
theorem Body.project_iff (sig : b.selector.scheme = f.scheme) {Γ : Ctx n m}
    (x : Term (b.site.view [] b.fuel).frag Γ (f.record σ).branch.self)
    (δ : TyEnv n) (ρ : @Env _ _ P.types δ Γ) :
    letI := P.types
    let r := b.ref f ops σ
    let v : Elaboration.Body _ f.scheme := sig ▸ b.plain
    (Linker.beta (.app (Linker.insertBody r v) x)).eval M δ ρ =
      ((f.record σ).branch.get ops x f.id.slot).eval M δ ρ ↔
        Linker.instanceValue M r v δ (x.eval M δ ρ) =
          (f.record σ).branch.project δ (x.eval M δ ρ) f.id.slot := by
  dsimp only
  erw [Linker.eval_beta, Datatype.Adapter.Focus.selection]
  erw [← @Linker.eval_insertBody_value _ P.types _ _ _ M _ _ δ ρ]; rfl

end Silmaril.Logic.Lem.Directives.Inactive.Replacement.Field
