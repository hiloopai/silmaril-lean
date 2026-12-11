module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Body

/-! # Instance rows and dictionary slots in their two source orders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration
open Pattern (Locals)

variable {g : Store} {ns : Namespace} {d : Surface.Decl} {ps : List String}
    {l : Locals ps.length} {n : Nat} {D : TypeModel}

structure Fields (n : Nat) where
  count : Nat
  name : Fin count → String
  type : Ctx n count

def Fields.ofClass (c : Classes.Class) (a : Ty n) : Fields n :=
  ⟨_, fun i => (c.methods.get i).1, c.field a⟩

def Fields.ofSize (a : Numeric.Class.Instance) : Fields 0 :=
  ⟨_, fun i => (a.cls.method i).name.val, a.cls.atWidth a.width⟩

def methods : Surface.DeclNode → List Surface.ValueDef
  | .instanceDef _ _ _ _ ds => ds
  | _ => []

abbrev Index (d : Surface.Decl) := Fin (Whole.operands d.val).length

/-- Every original field has exactly one written method, even when
omitted from the selected dictionary. Slots may permute the written
order but must preserve names and specialized types. -/
structure Rows (g : Store) (ns : Namespace) (d : Surface.Decl) (ps : List String) (l : Locals ps.length)
    (all live : Fields ps.length) where
  binding : Index d → Binding
  field : Index d ≃ Fin all.count
  original (i : Index d) : (methods d.val)[i.val]? = some (.plain .all (binding i))
  same (i) : (Whole.operands d.val).get i = (binding i).body
  body (i) : Body g ns ps [] l (binding i) (all.name (field i)) (all.type (field i))
  slot : Fin live.count → Index d
  named (j) : live.name j = all.name (field (slot j))
  typed (j) : live.type j = all.type (field (slot j))

variable {all live : Fields ps.length}

def Rows.plan (xs : Rows g ns d ps l all live) : Plan d := fun i => .single (xs.body i).demand

/-- The empty product marker emitted by dictionary packing is true. -/
def tail {δ : TyEnv n} : {k : Nat} → {ts : Ctx n k} → @Val _ D δ (Classes.Dictionary.type ts) → Bool
  | 0, _, x => x
  | _+1, _, x => tail (δ := δ) x.2

def Rows.Holds (xs : Rows g ns d ps l all live) {δ : TyEnv ps.length}
    (obs : @Patterns.Ops D _ δ) (ρ : Env δ l.ctx) (ops : xs.plan.Value (D := D))
    (dict : Val δ (Classes.Dictionary.type live.type)) : Prop :=
  tail (δ := δ) (ts := live.type) dict = true ∧
  ∀ j, (xs.body (xs.slot j)).Holds obs ρ (ops (xs.slot j) ())
    (xs.typed j ▸ Classes.Dictionary.get δ dict j)

structure Spec where
  sig : Signature
  needs : List (Classes.Requirement sig.params.length)

abbrev Spec.qualified (u : Spec) : Classes.Qualified := ⟨u.sig.scheme, u.needs⟩

/-- The parameter names and carrier share one telescope definitionally. -/
structure Instance where
  spec : Spec
  cls : Classes.Class
  isDefault : Bool
  valid : Classes.Profile.Valid ⟨cls, spec.qualified, isDefault⟩
  bodies : cls.Field → Surface.Expr

def Instance.parsed (a : Instance) : Classes.Source.ParsedInstance :=
  ⟨a.spec.sig.params, _, a.valid, a.bodies⟩

def Instance.retained (a : Instance) (g : Store) : Classes.Profile :=
  ⟨(inventory g).context.carrierClass a.cls, a.spec.qualified, a.isDefault⟩

abbrev Instance.Bodies (a : Instance) (g : Store) (s : Scope) (d : Surface.Decl) :=
  Rows g s.visible d a.spec.sig.params (locals a.spec.qualified)
    (Fields.ofClass a.cls a.spec.sig.result) (Fields.ofClass (a.retained g).cls a.spec.sig.result)

def Instance.Visible (a : Instance) (g : Store) (s : Scope) : Prop :=
  let c := (a.retained g).cls
  ∀ i : c.Field, let k := Classes.Adapter.methodKey c i
    s.visible.Resolves [(c.methods.get i).1] k ∧ (inventory g).context.methods.lookup k = some ⟨c, i⟩

/-- Numeric classes retain all fields, including hidden ones. -/
abbrev SizeBodies (a : Numeric.Class.Instance) (g : Store) (s : Scope) (d : Surface.Decl) :=
  Rows g s.visible d [] [] (Fields.ofSize a) (Fields.ofSize a)

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
