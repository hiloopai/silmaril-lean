module

public import Silmaril.Logic.Lem.Numeric.Class.Selector
public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Signature
public import Silmaril.Logic.Lem.Classes.Adapter.Mixed

/-! # Numeric instance heads and ordered dictionary bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Elaboration (Key Namespace Scope World Check reject)
open Classes

abbrev Method := Σ c : Header, c.Index

inductive Note where
  | header (c : Header)
  | method (c : Header) (i : c.Index)
  | factory (cls : Key) (width : Nat) (key : Key)
  | pending (key : Key) (q : Qualified)
  | signature (key : Key) (q : Qualified)

def Note.inputs : Note → Option (Key × Elaboration.FamilyInputs)
  | .method c i => some (c.key i, c.inputs i)
  | .signature k q => some (k, q.inputs)
  | _ => none

def signatures (ns : List Note) : List (Key × Qualified) :=
  ns.filterMap fun n => match n with
    | .method c i => some (c.key i, c.qualified i)
    | .signature k q => some (k, q)
    | _ => none

def specifications (ns : List Note) : List (Key × Qualified) :=
  ns.filterMap fun n => match n with | .pending k q => some (k, q) | _ => none

def headers (ns : List Note) : List (Key × Header) :=
  ns.filterMap fun n => match n with | .header c => some (c.path, c) | _ => none

def methods (ns : List Note) : List (Key × Method) :=
  ns.filterMap fun n => match n with | .method c i => some (c.key i, ⟨c, i⟩) | _ => none

/-- Newest first. Equality of erased method types cannot substitute
for equality of either the canonical class key or its width. -/
def factories (ns : List Note) : List ((Key × Nat) × Key) :=
  ns.filterMap fun n => match n with | .factory c v k => some ((c, v), k) | _ => none

def moduleName (k : Key) := String.intercalate "_" (["Instance"] ++ k ++ ["const"])

def fresh (s : Scope) (ns : List Note) (c : Header) : Bool :=
  !s.modules.contains (moduleName c.path) && (factories ns).all fun ((k, _), x) =>
    x.dropLast != s.path || moduleName k != moduleName c.path

/-- Pinned Lem permits literal numeric instance heads. An arithmetic
expression that happens to evaluate to a literal is not such a head. -/
def literal : Surface.LengthNode → Option Nat
  | .const v => some v
  | .paren x => literal x.val
  | _ => none

def width? (arg : Surface.TypeNode) := (Elaboration.sizeArg arg).bind fun x => literal x.val

structure Instance where
  cls : Header
  width : Nat
  bodies : cls.Index → Surface.Expr

/-- A qualified class head does not open its methods. Published names
must resolve to this class in the instance scope. For a selector
omitted on the target, require the class itself in scope and refuse
a conflicting value. Its dictionary slot still has to be checked. -/
def Header.MethodsVisible (c : Header) (s : Scope) (notes : List Note) : Prop :=
  ∀ i : c.Index, let k := s.visible.values.lookup (c.method i).name.val
    let m := (methods notes).lookup (c.key i)
    if m.isSome then k = some (c.key i) ∧ m.map (fun x => (x.1.path, x.2.val)) = some (c.path, i.val)
    else k = none ∧ Classes.Adapter.classKey s.visible [c.path.getLastD ""] = some c.path

instance (c : Header) (s : Scope) (notes : List Note) : Decidable (c.MethodsVisible s notes) := by
  unfold Header.MethodsVisible; infer_instance

inductive InstanceIn (s : Scope) (ns : List Note) : Surface.DeclNode → Instance → Prop where
  | mk {path arg ds c width es bs} :
      Classes.Adapter.classKey s.visible (Elaboration.components path) = some c.path →
      (headers ns).lookup c.path = some c → fresh s ns c → width? arg.val = some width →
      c.MethodsVisible s ns → Classes.Source.MethodsIn s.visible ds es →
      (c.fields.map (·.1.name.val)).Nodup → (es.map Prod.fst).Perm (c.fields.map (·.1.name.val)) →
      (∀ i, es.lookup (c.method i).name.val = some (bs i)) →
      InstanceIn s ns (.instanceDef false none path arg ds) ⟨c, width, bs⟩

theorem InstanceIn.resolves {s notes d a} (h : InstanceIn s notes d a) (i : a.cls.Index)
    (active : ((methods notes).lookup (a.cls.key i)).isSome) :
    s.visible.Resolves [(a.cls.method i).name.val] (a.cls.key i) := by
  cases h with | mk _ _ _ _ visible _ _ _ _ =>
    have hi := visible i; simp only [active, ↓reduceIte] at hi; exact .value hi.1

def readInstance (s : Scope) (ns : List Note) (d : Surface.Decl) :
    Check {v // InstanceIn s ns d.val v} :=
  match d with
  | ⟨sp, .instanceDef false none path arg ds⟩ =>
    match hk : Classes.Adapter.classKey s.visible (Elaboration.components path), hw : width? arg.val with
    | some k, some width =>
      match hc : (headers ns).lookup k with
      | none => reject sp "expected a numeric class"
      | some c => do
        if ok : k = c.path ∧ fresh s ns c then
          if visible : c.MethodsVisible s ns then
            let ⟨es, hm⟩ ← Classes.Source.methodsIn s.visible sp ds
            if all : (c.fields.map (·.1.name.val)).Nodup ∧ (es.map Prod.fst).Perm (c.fields.map (·.1.name.val)) then
              let pick := fun i => es.lookup (c.method i).name.val
              if haveAll : ∀ i, (pick i).isSome then
                let bs := fun i => (pick i).get (haveAll i)
                return ⟨⟨c, width, bs⟩, .mk (ok.1 ▸ hk) (ok.1 ▸ hc) ok.2 hw visible hm all.1 all.2
                  (fun i => (Option.some_get (haveAll i)).symm)⟩
              else reject sp "missing numeric instance method"
            else reject sp "numeric instance methods must match the class exactly"
          else reject sp "numeric instance method is not in scope for this class"
        else reject sp "duplicate numeric instance module"
    | _, _ => reject sp "expected a literal numeric instance head"
  | other => reject other.span "expected an ordinary numeric instance without quantifiers"

namespace Instance
variable (a : Instance) (w : World)
abbrev Terms := ∀ i, Core.Term w.frag Fin.elim0 (a.cls.atWidth a.width i)
def body (xs : a.Terms w) : Elaboration.Body w.frag (a.cls.factory a.width) :=
  Dictionary.pack w.data xs

theorem field_value (on : w.rules.isSome) (xs : a.Terms w) (δ : Core.TyEnv 0) (j : a.cls.Index) :
    letI := w.types
    Dictionary.get δ ((a.body w xs).value w.runtime δ) j = (xs j).value w.runtime δ :=
  letI := w.types
  Dictionary.get_pack w.runtime δ _ w.data (w.dataLaw on) xs j

end Instance
end Silmaril.Logic.Lem.Numeric.Class
