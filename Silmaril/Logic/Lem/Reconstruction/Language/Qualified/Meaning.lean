module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Defs

/-! # Source equations for constrained symbols at every permissible assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration
variable {D : TypeModel} {g out : Store} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
    {pub : Publication} {plan : Plan d} {k : Key} {b : Binding} {x : String}

abbrev Observe (D : TypeModel) := ∀ {n} (δ : TyEnv n), @Patterns.Ops D n δ

def Selectors (c : Classes.Class) (M : @Model D (fragment g)) : Prop :=
  ∀ i : c.Field, ∃ h, ∀ (δ : TyEnv 1) (dict : Val δ (c.dict (.param 0))),
    M _ (.method c i h) δ dict = (c.field_param i ▸ Classes.Dictionary.get δ dict i : Val δ (c.methods.get i).2)

def LengthSelectors (t : Surface.Target) (c : Numeric.Class.Header) (M : @Model D (fragment g)) : Prop :=
  ∀ i ∈ c.active t, ∃ h, ∀ w (δ : TyEnv 0) (dict : Val δ (c.factory w).body),
    let v := M _ (.family (c.key i) (c.qualified i) h (fun _ => w) (by intro _ bad; cases bad)) δ
    (c.selector_at i w ▸ v : Val δ (.arr _ _)) dict = Classes.Dictionary.get δ dict i

/-- A pattern and an explicit qualified call read the same factory.
Its key and entire builder scheme determine the polymorphic value. -/
def FactoryAgrees (obs : Observe D) (M : Model (fragment g)) {k p}
    (h : (k, p) ∈ (inventory g).context.factories) : Prop :=
  ∀ {n} (δ : TyEnv n), (obs δ).factories p.builder.lower k = M _ (.factory k p h)

def Instance.Implements (a : Instance) (rows : a.Bodies g s d) (obs : Observe D)
    (M : Model (fragment out)) (ops : rows.plan.Value (D := D)) : Prop :=
  let q := a.spec.qualified
  let r := a.retained g
  ∃ h, FactoryAgrees obs M h ∧ ∀ δ ds,
    rows.Holds (obs δ) (push [] (fun i => i.elim0) (names q) (q.domains Ty.param) ds) ops
      (Curried.uncurry δ (q.domains Ty.param) _ (M _ (.factory (factoryKey s d) r h) δ) ds)

def LengthInstance (a : Numeric.Class.Instance) (rows : SizeBodies a g s d)
    (obs : Observe D) (M : Model (fragment out)) (ops : rows.plan.Value (D := D)) : Prop :=
  ∃ h seen, ∀ δ : TyEnv 0, rows.Holds (obs δ) (fun i => i.elim0) ops
    (M _ (.lengthFactory (factoryKey s d) a.cls a.width h seen) δ)

def Spec.Equation (u : Spec) (body : u.Body g s b x) (obs : Observe D)
    (rhs : body.demand.Value (D := D)) (M : Model (fragment out)) (c : Slot out u.qualified.lower) : Prop :=
  let q := u.qualified
  ∀ δ ds, body.Holds (obs δ) (push [] (fun i => i.elim0) (names q) (q.domains Ty.param) ds) rhs
    (Curried.uncurry δ (q.domains Ty.param) _ (M _ c δ) ds)

def FamilyEquation (q : Numeric.Class.Qualified) (body : SizeBody q g s b x) (obs : Observe D)
    (rhs : ∀ ν, (body ν).demand.Value (D := D)) (M : Model (fragment out)) : Prop :=
  ∃ h, ∀ (ν : Width q) δ ds,
    let sym := Slot.family (s.key x) q h ν.val ν.property
    (body ν).Holds (obs δ) (push [] (fun i => i.elim0) (sizeNames q) (domains q ν.val) ds) (rhs ν)
      (Curried.uncurry δ (domains q ν.val) _ (lower_eq q ν.val ▸ M _ sym δ) ds)

inductive Original (g : Store) : Key → Classes.Qualified → Type where
  | value (key : Key) (q : Classes.Qualified)
      (h : (inventory g).context.qualified.lookup key = some q) : Original g key q
  | method (c : Classes.Class) (i : c.Field)
      (h : (inventory g).context.methods.lookup (Classes.Adapter.methodKey c i) = some ⟨c, i⟩) :
      Original g (Classes.Adapter.methodKey c i) (c.signature i)

def Original.slot : {k : Key} → {q : Classes.Qualified} → Original g k q → Slot g q.lower
  | _, _, .value k q h => .value k q h
  | _, _, .method c i h => .method c i h

def first {e} (h : Whole.operands d.val = [e]) : Index d := Fin.cast (congrArg List.length h.symm) (0 : Fin 1)

/-- Reservations impose no equation. An inline replacement must agree
with the existing symbol. Factory equations read the selected slots in
declaration order, not the order in which their bodies were written. -/
def Rule.Means (r : Rule t g s d pub out plan) (obs : Observe D) (before : Model (fragment g))
    (after : Model (fragment out)) (ops : plan.Value (D := D)) : Prop :=
  match r with
  | .cls c .. => Selectors (Classes.Adapter.targetClass c (Classes.Adapter.activeFields t d.val c)) after
  | .lengthClass c .. => LengthSelectors t c after
  | .instanceDef a rows .. => a.Implements rows obs after ops
  | .lengthInstance a rows .. => LengthInstance a rows obs after ops
  | .spec .. | .sizeSpec .. => True
  | .value x u body atDecl .. =>
    ∃ h, u.Equation body obs (ops (first atDecl.one) ()) after
      (.value (s.key (Classes.Adapter.primary s x)) u.qualified h)
  | .sizeValue q _ body .. => FamilyEquation q body obs (ops (first rfl)) after
  | .replacement (key := key) u body .. =>
    ∃ c : Original g key u.qualified, u.Equation body obs (ops (first rfl) ()) before c.slot

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
