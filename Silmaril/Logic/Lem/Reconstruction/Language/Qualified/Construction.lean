module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Meaning

/-! # Constructing class symbols from the open operand values -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration
variable {D : TypeModel} {g out : Store} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
    {pub : Publication} {plan : Plan d} {b : Binding} {x : String} {n : Nat}

def pack {δ : TyEnv n} : {k : Nat} → {ts : Ctx n k} → @Env _ _ D δ ts → Val δ (Classes.Dictionary.type ts)
  | 0, _, _ => true
  | _+1, _, xs => (xs 0, pack (δ := δ) (Fin.tail xs))

noncomputable def Rows.value {ns ps l all live} (xs : Rows g ns d ps l all live)
    {δ : TyEnv ps.length} (obs : @Patterns.Ops D _ δ) (ρ : Env δ l.ctx)
    (ops : xs.plan.Value (D := D)) : Val δ (Classes.Dictionary.type live.type) :=
  pack (δ := δ) (ts := live.type) fun j =>
    (xs.typed j).symm ▸ (xs.body (xs.slot j)).denote obs ρ (ops (xs.slot j) ())

noncomputable def Instance.value (a : Instance) (rows : a.Bodies g s d) (obs : Observe D)
    (ops : rows.plan.Value (D := D)) (δ : TyEnv a.spec.sig.params.length) :
    Val δ (a.retained g).builder.lower.body :=
  let q := a.spec.qualified
  Curried.curry δ (q.domains Ty.param) _ fun ds =>
    rows.value (obs δ) (push [] (fun i => i.elim0) (names q) (q.domains Ty.param) ds) ops

noncomputable def Spec.value (u : Spec) (body : u.Body g s b x) (obs : Observe D)
    (rhs : body.demand.Value (D := D)) (δ : TyEnv u.sig.params.length) : Val δ u.qualified.lower.body :=
  let q := u.qualified
  Curried.curry δ (q.domains Ty.param) _ fun ds =>
    body.denote (obs δ) (push [] (fun i => i.elim0) (names q) (q.domains Ty.param) ds) rhs

noncomputable def sizeValue (q : Numeric.Class.Qualified) (body : SizeBody q g s b x) (obs : Observe D)
    (rhs : ∀ ν, (body ν).demand.Value (D := D)) (ν : Width q) (δ : TyEnv q.plain.params.types.length) :
    Val δ (Ty.arrows (domains q ν.val) (q.plain.scheme.body.erase ν.val)) :=
  Curried.curry δ (domains q ν.val) _ fun ds =>
    (body ν).denote (obs δ) (push [] (fun i => i.elim0) (sizeNames q) (domains q ν.val) ds) (rhs ν)

/-- A sufficient realization by the existing projections and by
currying and packing. Only this construction chooses a value on misses. -/
def Rule.Realized (r : Rule t g s d pub out plan) (obs : Observe D) (before : Model (fragment g))
    (after : Model (fragment out)) (ops : plan.Value (D := D)) : Prop :=
  match r with
  | .cls c .. =>
    let dst := Classes.Adapter.targetClass c (Classes.Adapter.activeFields t d.val c)
    ∀ i : dst.Field, ∃ h, after _ (.method dst i h) = (dst.selector i (Hom.id _)).value Data.model
  | .lengthClass c .. =>
    ∀ i ∈ c.active t, ∃ h, ∀ w, let ν := fun _ => w
      after _ (.family (c.key i) (c.qualified i) h ν (by intro _ bad; cases bad)) =
        (c.code i).model Data.model _ (.mk ν (by intro _ bad; cases bad))
  | .instanceDef a rows .. =>
    ∃ h, FactoryAgrees obs after h ∧ after _ (.factory (factoryKey s d) (a.retained g) h) = a.value rows obs ops
  | .lengthInstance a rows .. =>
    ∃ h reg, ∀ δ, after _ (.lengthFactory (factoryKey s d) a.cls a.width h reg) δ =
      rows.value (obs δ) (fun i => i.elim0) ops
  | .spec .. | .sizeSpec .. => True
  | .value x u body origin .. =>
    ∃ h, after _ (.value (s.key (Classes.Adapter.primary s x)) u.qualified h) =
      u.value body obs (ops (first origin.one) ())
  | .sizeValue (x := key) q _ body .. =>
    ∃ h, ∀ (ν : Width q) δ,
      lower_eq q ν.val ▸ after _ (.family (s.key key) q h ν.val ν.property) δ =
        Qualified.sizeValue q body obs (ops (first rfl)) ν δ
  | .replacement (key := key) u body .. =>
    ∃ c : Original g key u.qualified, before _ c.slot = u.value body obs (ops (first rfl) ())

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
