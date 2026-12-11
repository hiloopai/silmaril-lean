module

public import Silmaril.Logic.Lem.Classes.Passing.Defs
public import Silmaril.Logic.Lem.Classes.Source.Prefix
public import Silmaril.Logic.Lem.Directives.Process
public import Silmaril.Logic.Lem.Elaboration.Expression.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Annotation

/-! # Located Lem class declarations and constrained signatures

Module visibility, target selection and expression lowering belong to the
caller. Type formation and binding normalization reuse the Lem elaborator.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Source
open Elaboration (Check Key Namespace reject)

abbrev Lookup := Surface.Path → Option Class

/-- One class type parameter and one well-formed monotype per method. -/
inductive FieldsIn (ns : Namespace) (param : String) : List Surface.Method → List (String × Core.Ty 1) → Prop where
  | nil : FieldsIn ns param [] []
  | cons {m ms a as} : Elaboration.TypeIn ns [param] m.ty.val a → FieldsIn ns param ms as →
      FieldsIn ns param (m :: ms) ((m.name.val, a) :: as)

def fieldsIn (ns : Namespace) (fuel : Nat) (param : String) :
    (ms : List Surface.Method) → Check {fs // FieldsIn ns param ms fs}
  | [] => .ok ⟨[], .nil⟩
  | m :: ms => do
    let ⟨a, ha⟩ ← Elaboration.lowerTypeIn ns [param] fuel m.ty
    let ⟨fs, hf⟩ ← fieldsIn ns fuel param ms
    return ⟨(m.name.val, a) :: fs, .cons ha hf⟩

/-- Retain the original target selectors and ASCII annotations for the linker. -/
inductive ClassIn (ns : Namespace) (scope : Key) : Surface.DeclNode → Class → Prop where
  | mk (flag name p ms fs) : FieldsIn ns p.val ms fs → (fs.map Prod.fst).Nodup →
      ClassIn ns scope (.classDef flag name (.ty p) ms) ⟨scope ++ [name.val], fs, flag⟩

def readClassIn (ns : Namespace) (fuel : Nat) (scope : Key) (d : Surface.Decl) :
    Check {c // ClassIn ns scope d.val c} :=
  match d with
  | ⟨span, .classDef flag name (.ty p) ms⟩ => do
    let ⟨fs, hf⟩ ← fieldsIn ns fuel p.val ms
    if h : (fs.map Prod.fst).Nodup then
      return ⟨⟨scope ++ [name.val], fs, flag⟩, .mk flag name p ms fs hf h⟩
    else reject span "duplicate class method"
  | d => reject d.span "expected a class with a type parameter"

inductive Constraints (lookup : Lookup) (ps : List String) :
    List (Surface.Path × Surface.Param) → List (Requirement ps.length) → Prop where
  | nil : Constraints lookup ps [] []
  | cons {p x c i src qs} : lookup p = some c → ps.get i = x.val →
      Constraints lookup ps src qs → Constraints lookup ps ((p, .ty x) :: src) (⟨c, i⟩ :: qs)

def constraints (lookup : Lookup) (ps : List String) :
    (src : List (Surface.Path × Surface.Param)) → Check {qs // Constraints lookup ps src qs}
  | [] => .ok ⟨[], .nil⟩
  | (_, .length x) :: _ => reject x.span "numeric class constraints are unsupported"
  | (p, .ty x) :: rest =>
    match h : lookup p with
    | none => reject p.root.span "unknown class"
    | some c => do
      if hi : ps.idxOf x.val < ps.length then
        let ⟨qs, hq⟩ ← constraints lookup ps rest
        return ⟨⟨c, ⟨ps.idxOf x.val, hi⟩⟩ :: qs, .cons h (List.getElem_idxOf hi) hq⟩
      else reject x.span "unbound class parameter"

/-- The underlying type and class prefix refer to exactly the same parameter order. -/
structure SignatureIn (ns : Namespace) (lookup : Lookup) (s : Surface.Scheme) where
  sig : Elaboration.Signature
  specifies : Elaboration.SpecifiesIn ns (withoutClasses s) sig
  needs : List (Requirement sig.params.length)
  classes : Constraints lookup sig.params (predicates s) needs
  valid : Qualified.Valid ⟨sig.scheme, needs⟩
  shape : Option {k : Elaboration.Shape.Scheme sig.scheme // Elaboration.Shape.TypeOf ns sig.params s.body.val k.val}

def SignatureIn.qualified {ns lookup s} (v : SignatureIn ns lookup s) : Qualified := ⟨v.sig.scheme, v.needs⟩

def signatureIn (ns : Namespace) (lookup : Lookup) (fuel : Nat) (s : Surface.Scheme) :
    Check (SignatureIn ns lookup s) := do
  let ⟨sig, hs⟩ ← Elaboration.signatureIn ns fuel (withoutClasses s)
  let ⟨qs, hq⟩ ← constraints lookup sig.params (predicates s)
  if h : Qualified.Valid ⟨sig.scheme, qs⟩ then
    return ⟨sig, hs, qs, hq, h, Elaboration.Shape.specification (s := withoutClasses s) fuel hs⟩
  else reject s.body.span "duplicate constraint or explicit use of an inline class"

/-- Lem implicitly inlines instance methods. Only variables can appear
in the argument list of the declaration. Patterns inside the RHS retain
their usual meaning, even when the entire RHS is a lambda. -/
inductive Argument (ns : Namespace) : Surface.PatternNode → String → Prop where
  | name (n : Surface.Name) : ns.constructorAt [n.val] = none → Argument ns (.app ⟨n, []⟩ []) n.val
  | typed {p : Surface.Pattern} {t x} : Argument ns p.val x → Argument ns (.typed p t) x
  | paren {p : Surface.Pattern} {x} : Argument ns p.val x → Argument ns (.paren p) x

def Arguments (ns : Namespace) (ps : List Surface.Pattern) (xs : List String) : Prop :=
  List.Forall₂ (fun p x => Argument ns p.val x) ps xs

def argumentName (ns : Namespace) (p : Surface.PatternNode) : Option String := do
  let x ← Directives.formal p
  guard (ns.constructorAt [x.val]).isNone
  return x.val

def argumentNames (ns : Namespace) (ps : List Surface.Pattern) : Option (List String) :=
  ps.mapM fun p => argumentName ns p.val

def validFormals (ns : Namespace) : Surface.BindingHead → Bool
  | .value _ => true
  | .function _ ps => (argumentNames ns ps).any fun names => decide names.Nodup

inductive MethodsIn (ns : Namespace) : List Surface.ValueDef → List (String × Surface.Expr) → Prop where
  | nil : MethodsIn ns [] []
  | cons {b x e ds es} : validFormals ns b.head → Elaboration.bindingRhs b = some (x, e) →
      MethodsIn ns ds es → MethodsIn ns (.plain .all b :: ds) ((x.val, e) :: es)

def methodsIn (ns : Namespace) (span : Surface.Span) :
    (ds : List Surface.ValueDef) → Check {es // MethodsIn ns ds es}
  | [] => .ok ⟨[], .nil⟩
  | .plain .all b :: ds =>
    if valid : validFormals ns b.head then
      match h : Elaboration.bindingRhs b with
      | none => reject span "unsupported instance binding"
      | some (x, e) => do
        let ⟨es, he⟩ ← methodsIn ns span ds
        return ⟨(x.val, e) :: es, .cons valid h he⟩
    else reject span "instance method arguments must be distinct variables"
  | _ => reject span "expected plain, untargeted instance methods"

structure ParsedInstance where
  params : List String
  profile : Profile
  valid : profile.Valid
  bodies : profile.cls.Field → Surface.Expr

/-- Check source shape before tuple association or abbreviation expansion
erases distinctions. Only the outer head may be parenthesized. -/
def headShape (ns : Namespace) : Surface.TypeNode → Bool
  | .paren t => headShape ns t.val
  | .var _ => true
  | .tuple ts => ts.length >= 2 && ts.all (fun t => t.val matches .var _)
  | .arrow l r => (l.val matches .var _) && (r.val matches .var _)
  | .app p ts =>
    let k := Elaboration.components p
    ([["bool"], ["nat"], ["list"]].contains k || (ns.typeAt k).isSome) && ts.all (fun t => t.val matches .var _)
  | _ => false

/-- A bijection by primary method name. The class, prerequisites and
right-hand sides all come from the indicated declaration. -/
inductive InstanceUsing (ns : Namespace) (heads lookup : Lookup) : Surface.DeclNode → ParsedInstance → Prop where
  | mk {flag quant path arg defs c} (s : SignatureIn ns lookup ⟨quant, arg⟩) (es) (bs : c.Field → Surface.Expr)
      (valid : Profile.Valid ⟨c, s.qualified, flag⟩) :
      heads path = some c → headShape ns arg.val → MethodsIn ns defs es →
      (c.methods.map Prod.fst).Nodup → (es.map Prod.fst).Perm (c.methods.map Prod.fst) →
      (∀ i, es.lookup (c.methods.get i).1 = some (bs i)) →
      InstanceUsing ns heads lookup (.instanceDef flag quant path arg defs) ⟨s.sig.params, _, valid, bs⟩

def readInstanceUsing (ns : Namespace) (heads lookup : Lookup) (fuel : Nat) (d : Surface.Decl) :
    Check {v // InstanceUsing ns heads lookup d.val v} :=
  match d with
  | ⟨span, .instanceDef flag quant path arg defs⟩ =>
    match hc : heads path with
    | none => reject path.root.span "unknown instance class"
    | some c => do
      let s ← signatureIn ns lookup fuel ⟨quant, arg⟩
      let r : Profile := ⟨c, s.qualified, flag⟩
      if hv : r.Valid ∧ headShape ns arg.val then
        let ⟨es, he⟩ ← methodsIn ns span defs
        if hn : (c.methods.map Prod.fst).Nodup ∧ (es.map Prod.fst).Perm (c.methods.map Prod.fst) then
          let pick := fun i : c.Field => es.lookup (c.methods.get i).1
          if h : ∀ i, (pick i).isSome then
            let bs := fun i => (pick i).get (h i)
            return ⟨⟨s.sig.params, r, hv.1, bs⟩, .mk s es bs hv.1 hc hv.2 he hn.1 hn.2
              (fun i => (Option.some_get (h i)).symm)⟩
          else reject span "missing instance method"
        else reject span "instance methods must match the class exactly"
      else reject span "invalid instance head or prerequisites"
  | d => reject d.span "expected an instance declaration"

/-- The two lookups coincide when all method fields are retained.
A target may use a smaller dictionary in the constraint prefix while
still checking the head and bindings against the original class. -/
abbrev InstanceIn (ns : Namespace) (lookup : Lookup) := InstanceUsing ns lookup lookup
abbrev readInstanceIn (ns : Namespace) (lookup : Lookup) := readInstanceUsing ns lookup lookup

-- Entry points in the initial type namespace.
abbrev Methods := MethodsIn (.mk [] [] [])
abbrev methods := methodsIn (.mk [] [] [])
abbrev Fields := FieldsIn (.mk [] [] [])
abbrev fields := fieldsIn (.mk [] [] [])
abbrev ClassOf := ClassIn (.mk [] [] [])
abbrev readClass := readClassIn (.mk [] [] [])
abbrev Signature := SignatureIn (.mk [] [] [])
abbrev signature := signatureIn (.mk [] [] [])
abbrev InstanceOf := InstanceIn (.mk [] [] [])
abbrev readInstance := readInstanceIn (.mk [] [] [])

def visible (d : Surface.DeclNode) (target : Surface.Target) (name : String) (i : Nat) : Bool :=
  let ms := match d with | .classDef _ _ _ methods => methods | _ => []
  match ms[i]? with
  | none => false
  | some m => Elaboration.selected target m.targets && (m.name.val == name || m.ascii == some name)

/-- Return a field only for an unambiguous primary or ASCII name available
on the chosen target. The linker supplies the class declaration. -/
def method? {ns : Namespace} {scope : Key} {d : Surface.DeclNode} (c : {c // ClassIn ns scope d c})
    (target : Surface.Target) (name : String) : Option c.val.Field :=
  match (List.finRange c.val.methods.length).filter (fun i => visible d target name i.val) with
  | [i] => some i
  | _ => none

/-- The caller resolves each source body in the same preceding environment.
No method of the new instance is installed while another is being checked. -/
def ParsedInstance.factory {F : Core.Fragment} (v : ParsedInstance) (B : Backend F)
    (lower : List String → Surface.Expr → Option (Inference.Expr (source F) 0)) :
    Option (Body F v.profile.builder.lower) := do
  let es ← collect fun i => lower v.params (v.bodies i)
  B.factory v.profile es

/-- Extend the instance table over the world's new factory symbol,
preserving the optional override warning from `register`. The caller
chooses a fresh canonical key and supplies the checked factory body. -/
def ParsedInstance.install (v : ParsedInstance) (w : Elaboration.World) (B : Backend w.frag)
    (t : Body w.frag v.profile.builder.lower) (key : Key) :
    Option (Backend (w.extend key _ t).frag × Option (Entry (w.extend key _ t).frag)) := do
  guard (w.lookup key).isNone
  let b := B.map (Core.Hom.left (G := Elaboration.single v.profile.builder.lower))
  let r : Entry (w.extend key _ t).frag := ⟨v.profile, v.valid, .inr .fresh⟩
  let (rs, old) ← register b.instances b.depth r
  return ({ b with instances := rs }, old)

end Silmaril.Logic.Lem.Classes.Source
