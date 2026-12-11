module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Rows

/-! # Type and length classes, instances and qualified bindings -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration
section
variable {g : Store} {s : Scope} {d : Surface.Decl} {x : String} {b : Binding}

def add (g : Store) (note : Classes.Adapter.Note) : Store :=
  {g with ordinary := note :: g.ordinary}

def record (g : Store) (note : Numeric.Class.Note) : Store :=
  {g with numeric := note :: g.numeric}

def lengthClass (t : Surface.Target) (g : Store) (c : Numeric.Class.Header) : Store :=
  {g with numeric := .header c :: (c.active t).reverse.map (.method c) ++ g.numeric}

def factoryKey (s : Scope) (d : Surface.Decl) := s.key (Classes.Adapter.factoryName d.span)

def sizePublication (ty : Surface.Scheme) (x : String) (ascii : Option String)
    (q : Numeric.Class.Qualified) : Publication :=
  if Numeric.Class.Qualified.requested ty then q.pending x ascii
  else {pendingFamily := some (x, ascii, q.lower),
        metadata := if q.needs.isEmpty then [] else [Numeric.Adapter.Constrained.tag x]}

/-- An unsigned binding can propose a well-formed scheme. A signed
one must reuse the identities frozen in the earlier lexical scope. -/
def Spec.Fits (u : Spec) (g : Store) (s : Scope) (x : String) : Prop :=
  s.pendingFamilies.lookup x = none ∧
  match (inventory g).spec s x with
  | some a => a = (u.sig.params, u.qualified)
  | none => ∃ ty, ∃ a : Classes.Source.SignatureIn s.visible ((inventory g).constraints s.visible) ty,
      a.sig = u.sig ∧ a.qualified = u.qualified

def FitsSize (g : Store) (s : Scope) (x : String) (q : Numeric.Class.Qualified) : Prop :=
  s.pending.lookup x = none ∧ q.plain.params.sizes ≠ [] ∧
  match s.pendingFamilies.lookup x with
  | some a => a = q.lower ∧ (Numeric.Class.specifications g.numeric).lookup (s.key x) = some q
  | none => (Numeric.Class.specifications g.numeric).lookup (s.key x) = none ∧
      ∃ ty, Specifies g s.visible ty q

abbrev Spec.Body (u : Spec) (g : Store) (s : Scope) (b : Binding) (x : String) :=
  Qualified.Body g s.visible u.sig.params [] (locals u.qualified) b x u.sig.result

abbrev Width (q : Numeric.Class.Qualified) :=
  {ν : Numeric.Assignment q.plain.params.sizes.length // Numeric.Satisfies q.plain.scheme.ranges ν}

abbrev SizeBody (q : Numeric.Class.Qualified) (g : Store) (s : Scope) (b : Binding) (x : String) :=
  (ν : Width q) → Body g s.visible q.plain.params.types (sizes q ν.val)
    (sizeLocals q ν.val) b x (q.plain.scheme.body.erase ν.val)

def single {u : Spec} (body : u.Body g s b x) : Plan d := fun _ => .single body.demand

def sizePlan {q : Numeric.Class.Qualified} (populated : Nonempty (Width q)) (body : SizeBody q g s b x) :
    Plan d := fun _ => ⟨Width q, populated, fun ν => (body ν).demand⟩

end

inductive BindingAt : Surface.DeclNode → Binding → Prop where
  | plain {ts b} : BindingAt (.value (.plain ts b)) b
  | inline {ts b} : BindingAt (.value (.inline ts b)) b
  | transform {b} : BindingAt (.value (.transform .all b)) b

theorem BindingAt.one {d : Surface.Decl} {b : Binding} (h : BindingAt d.val b) : Whole.operands d.val = [b.body] := by
  generalize d.val = node at h ⊢; cases h <;> rfl

/-- A type-only reservation is distinct from a public definition.
Instances and definitions check all operands against the prior store. -/
inductive Rule (t : Surface.Target) (g : Store) (s : Scope) :
    (d : Surface.Decl) → Publication → Store → Plan d → Type 1 where
  | cls {sp flag x p ms} (c : Classes.Class)
      (keys : List {slot // Classes.Adapter.MethodKey s.visible (.ty p) (Classes.Adapter.activeMethods t ms) slot}) :
      Classes.Source.ClassIn s.visible s.path (.classDef flag x (.ty p) ms) c →
      Classes.Adapter.clearMethods s (Classes.Adapter.activeMethods t ms) →
      (∀ m ∈ Classes.Adapter.activeMethods t ms, g.Vacant (s.key m.name.val)) →
      Rule t g s ⟨sp, .classDef flag x (.ty p) ms⟩
        (Classes.Adapter.classNames s x.val (Classes.Adapter.activeMethods t ms) (keys.map Subtype.val))
        (add g (.cls c (Classes.Adapter.activeFields t (.classDef flag x (.ty p) ms) c))) (Plan.empty _ rfl)
  | lengthClass {sp flag x p ms pub} (c : Numeric.Class.Header) :
      Numeric.Class.ClassIn t s (.classDef flag x (.length p) ms) pub c →
      (∀ i ∈ c.active t, g.Vacant (c.key i)) →
      Rule t g s ⟨sp, .classDef flag x (.length p) ms⟩ pub (lengthClass t g c) (Plan.empty _ rfl)
  | instanceDef {d} (a : Instance) (rows : a.Bodies g s d) :
      (inventory g).Instance s.visible d.val a.parsed → a.Visible g s →
      Classes.Adapter.freshInstance s (inventory g).context a.parsed.profile →
      Rule t g s d (Classes.Adapter.instanceNames d.span)
        (add g (.factory (factoryKey s d) (a.retained g) none)) rows.plan
  | lengthInstance {d} (a : Numeric.Class.Instance) (rows : SizeBodies a g s d) :
      Numeric.Class.InstanceIn s g.numeric d.val a →
      Rule t g s d (Classes.Adapter.instanceNames d.span)
        (record g (.factory a.cls.path a.width (factoryKey s d))) rows.plan
  | spec {sp x ascii ty} (a : Classes.Source.SignatureIn s.visible ((inventory g).constraints s.visible) ty) :
      g.Vacant (s.key x.val) → a.needs ≠ [] →
      Rule t g s ⟨sp, .spec x ascii ty⟩ (Classes.Adapter.signatureNames x.val ascii a)
        (add g (.specification (s.key x.val) (a.sig.params, a.qualified))) (Plan.empty _ rfl)
  | sizeSpec {sp x ascii ty} (q : Numeric.Class.Qualified) :
      g.Vacant (s.key x.val) → q.plain.params.sizes ≠ [] → Specifies g s.visible ty q →
      Rule t g s ⟨sp, .spec x ascii ty⟩ (sizePublication ty x.val ascii q)
        (record g (.pending (s.key x.val) q)) (Plan.empty _ rfl)
  | value {d b} (x : Surface.Name) (u : Spec) (body : u.Body g s b x.val) :
      BindingAt d.val b → g.Vacant (s.key (Classes.Adapter.primary s x)) →
      u.Fits g s (Classes.Adapter.primary s x) →
      Rule t g s d (Classes.Adapter.definitionNames (Classes.Adapter.primary s x))
        (add g (.definition (s.key (Classes.Adapter.primary s x)) u.qualified)) (single body)
  | sizeValue {sp ts b x} (q : Numeric.Class.Qualified) (populated : Nonempty (Width q))
      (body : SizeBody q g s b x) : g.Vacant (s.key x) → FitsSize g s x q →
      Rule t g s ⟨sp, .value (.plain ts b)⟩ {families := [x]}
        (record g (.signature (s.key x) q)) (sizePlan populated body)
  | replacement {sp ts b x key rhs} (u : Spec) (body : u.Body g s b x) :
      Classes.Adapter.replacement s (.value (.inline ts b)) = some (key, rhs) →
      (inventory g).original s key = some (u.sig.params, u.qualified) →
      Rule t g s ⟨sp, .value (.inline ts b)⟩ (Classes.Adapter.replacementNames key) g (single body)

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
