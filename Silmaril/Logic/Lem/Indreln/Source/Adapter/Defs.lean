module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Meaning
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Keys.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Check
public import Silmaril.Logic.Lem.Elaboration.Shape.Annotation
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Standard file compiler policy for inductive declarations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core
open Elaboration (Scope World Key Entry Frame Publication Rules)

def Types.inScope (ns : Elaboration.Namespace) : Types :=
  ⟨Elaboration.TypeIn ns, Elaboration.lowerTypeIn ns⟩

namespace Adapter

mutual

/-- Include canonical keys below qualified imports and aliases too. -/
def relationKeys (withWitness : Bool) : Elaboration.Namespace → List Key
  | .table _ _ ms info =>
    (info.sources.filterMap fun (k, d) =>
      match d with
      | .relations _ rs _ => if rs.any (fun r =>
          k.getLast? == some r.name.val && (!withWitness || r.witness.isSome)) then some k else none
      | _ => none) ++
      moduleKeys withWitness ms

def moduleKeys (withWitness : Bool) : List (String × Elaboration.Namespace) → List Key
  | [] => []
  | (_, ns) :: ms => relationKeys withWitness ns ++ moduleKeys withWitness ms

end

abbrev earlier := relationKeys false
abbrev earlierModules := moduleKeys false

theorem earlierModules_eq (ms : List (String × Elaboration.Namespace)) :
    earlierModules ms = ms.flatMap (fun m => earlier m.2) := by
  induction ms with
  | nil => rfl
  | cons x xs ih => cases x; simp [earlierModules, moduleKeys, earlier] at *; assumption

def environment (s : Scope) : Environment :=
  {types := .inScope s.visible, typeNames := s.typeNames ++ s.builtins, relations := earlier s.visible,
   witnessed := relationKeys true s.visible}

/-- A result key is justified by the original header in the declaring
scope. Its erasure must equal the ordered checker carrier. -/
structure CheckerKey (s : Scope) (r : Surface.Relation) where
  name : Surface.Name
  check : r.check = some name
  wit : Surface.Name
  witness : r.witness = some wit
  ps : List String
  args : Telescope ps.length
  header : Header (environment s) ps r args
  pred : TupleShape.Key (Binders.predTy args.types)
  source : Elaboration.Shape.TypeOf s.visible ps r.scheme.body.val pred.val
  key : TupleShape.Key ((named s.path wit.val).arr (maybeTy (bundleTy args.types)))
  result : key.val = (named s.path wit.val).arr (maybeTy (checkerPayload (domains pred.val)))

def CheckerKey.binding {s r} (k : CheckerKey s r) : String × Elaboration.Shape.Binding :=
  (k.name.val, ⟨⟨k.ps.length, _⟩, k.key⟩)

def checkerKey? (s : Scope) (r : Surface.Relation) : Option (CheckerKey s r) :=
  match hc : r.check, hw : r.witness with
  | some name, some wit => do
    let ps ← Elaboration.parameters r.scheme.quant
    let ⟨t, h⟩ ← (linkHeader {types := .inScope s.visible} 256 ps r).toOption
    let a := (named s.path wit.val).arr (maybeTy (bundleTy t.types))
    if TupleShape.clear a then none else do
      let ⟨pred, src⟩ ← Elaboration.Shape.annotation s.visible ps 256 r.scheme.body (Binders.predTy t.types)
      let b := (named s.path wit.val).arr (maybeTy (checkerPayload (domains pred.val)))
      let ⟨key, eq⟩ ← Elaboration.Shape.pack (R := (· = b)) a b rfl
      return ⟨name, hc, wit, hw, ps, t, h, pred, src, key, eq⟩
  | _, _ => none

/-- The source key of a requested function. The original mode selects
input and output positions in the original relation header. -/
structure FunctionKey (s : Scope) (r : Surface.Relation) (j : Fin r.functions.length) where
  ps : List String
  args : Telescope ps.length
  header : Header (environment s) ps r args
  pred : TupleShape.Key (Binders.predTy args.types)
  source : Elaboration.Shape.TypeOf s.visible ps r.scheme.body.val pred.val
  arity : args.arity = (domains pred.val).length
  mode : Generation.Mode args.arity
  request : SpecifiesMode (r.witness.map (·.val)) (r.functions.get j).2.val mode
  witness : mode.witness = true → r.witness.isSome
  key : TupleShape.Key (modeCarrier mode args.types (named s.path (r.witness.map (·.val) |>.getD "")))
  shape : key.val = modeShape mode (fun i => (domains pred.val).get (i.cast arity))
    (named s.path (r.witness.map (·.val) |>.getD ""))

def FunctionKey.binding {s r j} (k : FunctionKey s r j) : String × Elaboration.Shape.Binding :=
  ((r.functions.get j).1.val, ⟨⟨k.ps.length, _⟩, k.key⟩)

def functionKey? (s : Scope) (r : Surface.Relation) (j : Fin r.functions.length) :
    Option (FunctionKey s r j) := do
  let ps ← Elaboration.parameters r.scheme.quant
  let ⟨t, h⟩ ← (linkHeader {types := .inScope s.visible} 256 ps r).toOption
  let wit := r.witness.map (·.val)
  let ⟨m, spec⟩ ← (readMode wit t.arity (r.functions.get j).2).toOption
  let w := named s.path (wit.getD "")
  let a := modeCarrier m t.types w
  if TupleShape.clear a then none else do
    let ⟨pred, src⟩ ← Elaboration.Shape.annotation s.visible ps 256 r.scheme.body (Binders.predTy t.types)
    if arity : t.arity = (domains pred.val).length then
      if hw : m.witness = true → r.witness.isSome then
        let b := modeShape m (fun i => (domains pred.val).get (i.cast arity)) w
        let ⟨key, eq⟩ ← Elaboration.Shape.pack (R := (· = b)) a b rfl
        return ⟨ps, t, h, pred, src, arity, m, spec, hw, key, eq⟩
      else none
    else none

def functionKeys (s : Scope) (r : Surface.Relation) : List (String × Elaboration.Shape.Binding) :=
  (List.finRange r.functions.length).filterMap fun j => (functionKey? s r j).map FunctionKey.binding

def publication (s : Scope) (rs : List Surface.Relation) (rules : List Surface.Rule) : Publication :=
  let ctors := rules.filterMap fun r =>
    if rs.any (fun m => m.name.val == r.relation.val && m.witness.isSome)
    then some (r.name.val ++ "_witness") else none
  let aux := rs.flatMap fun r => r.check.toList.map (·.val) ++ r.functions.map (·.1.val)
  {values := rs.map (·.name.val) ++ aux ++ ctors
   schemeKeys := (rs.filterMap fun r => (checkerKey? s r).map CheckerKey.binding) ++ rs.flatMap (functionKeys s)
   types := (witnessNames rs).map (nullary s.path)
   constructors := ctors}

def plan (_target : Surface.Target) (s : Scope) (d : Surface.Decl) :
    Option (Elaboration.Check Publication) :=
  match d.val with
  | .relations _ names rules => some (.ok (publication s names rules))
  | _ => none

variable {w : World} {s : Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked (environment s) w s rs rules)

inductive Symbol : Scheme → Type where
  | rel (i : Fin rs.length) : Symbol ⟨b.ps.length, predicateTypes b.sig i⟩
  | extra (hg : generates rs) (item : Item b) : Symbol ⟨b.ps.length, item.type⟩

abbrev fragment := Fragment.mk (Symbol b)

def spelling : Entry (fragment b) → String
  | ⟨_, .rel i⟩ => b.block.names i
  | ⟨_, .extra _ x⟩ => x.name

def symbols : List (Entry (fragment b)) :=
  (List.ofFn fun i => ⟨_, .rel i⟩) ++
    if h : generates rs then (items b).map fun x => ⟨_, .extra h x⟩ else []

def lookup (k : Key) :=
  (symbols b).find? fun c => s.key (spelling b c) == k

/-- Agreement with the independently planned publication is checked
before installing the batch. -/
def Advertised : Prop :=
  let names := (symbols b).map (spelling b)
  names = (publication s rs rules).values ∧ names.Nodup ∧ ∀ x ∈ names, (w.lookup (s.key x)).isNone

instance : Decidable (Advertised b) := by unfold Advertised; infer_instance

/-- The frame retains the designated runtime and earlier definitions.
It is independent of the generic interpretation outside these carriers. -/
def frame (Y : @Model w.types (fragment b)) : Frame :=
  (w.batch (lookup b) Y (fun [_] ty _ δ => (ty.body.denote δ).point)).frame

/-- Semantic requirements on a candidate batch, independent of a
search plan and of the installer. -/
def Interprets (Y : @Model w.types (fragment b)) : Prop :=
  letI := w.types
  (∀ i δ, Y _ (.rel i) δ = characteristic (b.block.denotes w.runtime δ) i) ∧
    ∀ hg : generates rs = true, ∃ C : Carriers b w.types,
      ∀ x δ, Meaning b C w.runtime δ x (Y _ (.extra hg x) δ)

def Justified (target : Surface.Target) (before : Frame) (s : Scope) (d : Surface.Decl)
    (p : Publication) (after : Frame) : Prop :=
  ∃ (w : World) (a : Export (environment s) w s target d) (Y : @Model w.types (fragment a.linked)),
    before = w.frame ∧ p = publication s a.members a.rules ∧ Advertised a.linked ∧
      Interprets a.linked Y ∧ after = frame a.linked Y

def policy (t : Surface.Target) : Rules :=
  {target := t, declaration := Justified t}

/-- An embedding of the original and generated symbols into a final
frame, preserving the earlier interpretation and each canonical key. -/
def Represents (v : Frame) : Prop :=
  ∃ (h : v.types = w.types) (f : Hom (w.frag.sum (fragment b)) v.frag),
    @Model.reduct w.types _ _ (Hom.left.comp f) (v.runtimeAt h) = w.runtime ∧
    Interprets b (@Model.reduct w.types _ _ (Hom.right.comp f) (v.runtimeAt h)) ∧
    ∀ c, v.lookup (s.key (spelling b c)) = some (c.map (Hom.right.comp f))

/-- A combined policy may admit other rules for other source constructs.
Admission of a relation group must still entail the inductive rules. -/
def OwnsRelations (r : Rules) : Prop :=
  ∀ w s span ts rs rules p v,
    let d : Surface.Decl := ⟨span, .relations ts rs rules⟩
    (r.declaration w s d p v ∨ ∃ cs, r.declarationStep w s d p v cs) →
      Justified r.target w s d p v

def Realized (v : World) (path : Key) (rs : List Surface.Relation) (rules : List Surface.Rule) : Prop :=
  ∃ (w : World) (s : Scope) (b : Linked (environment s) w s rs rules),
    s.path = path ∧ Advertised b ∧ Represents b v.frame

end Adapter
end Silmaril.Logic.Lem.Indreln.Source
