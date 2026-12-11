module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Reference

/-! # Qualified family declarations in the common Lem linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Elaboration (World Frame Key Namespace Rules NoteMap Publication Check reject components)
open Core (TypeModel)

abbrev Note := Key × Signature

/-- Both tables are projections of the same preceding world. -/
structure Site (w : World) where
  policy : Rules
  enabled : w.rules = some policy
  cls : NoteMap Classes.Adapter.Note policy.Note
  numeric : NoteMap Note policy.Note

variable {w : World}

def Site.inventory (i : Site w) (ns : Namespace) : Classes.Adapter.Inventory :=
  Classes.Adapter.inventory ((w.notesFor i.enabled).filterMap i.cls.get?) ns

def Site.table (i : Site w) : Table := (w.notesFor i.enabled).filterMap i.numeric.get?

def Site.lookup (i : Site w) (ns : Namespace) :=
  (i.inventory ns).constraints ns

def Site.read (i : Site w) (ns : Namespace) (sp : Surface.Span) :
    Check {b : Scope w // b.visible = ns ∧ b.ctx = (i.inventory ns).context ∧ b.table = i.table} := do
  let ctx := (i.inventory ns).context
  let some ⟨rs, hr⟩ := Classes.Adapter.load w ctx.factories | reject sp "invalid class instance table"
  return ⟨⟨ns, ctx, i.table, rs, hr⟩, rfl, rfl, rfl⟩

/-- Separate from ordinary method metadata. A family has no single
Core scheme in the ordinary overload view. -/
def tag (x : String) := "#numeric-qualified:" ++ x

def marked (ns : Namespace) (x : Key) : Bool :=
  Classes.Adapter.hasMetadata (x.dropLast ++ [tag (x.getLastD "")]) ns

def names (x : String) (ascii : Option String) (q : Signature) : Publication :=
  { pendingFamily := some (x, ascii, q.lower), metadata := [tag x] }

def mixed (s : Surface.Scheme) : Bool :=
  !(Classes.Source.predicates s).isEmpty && (Elaboration.parameters (Classes.Source.withoutClasses s).quant).isNone

/-- Dispatch only. Checking always revisits the original node and
resolves locals before globals. -/
def uses (ns : Namespace) : Nat → List String → Surface.ExprNode → Bool
  | 0, _, _ => true
  | fuel+1, ls, node =>
    let go := uses ns fuel ls
    match node with
    | .ident p => !ls.contains p.root.val && (Classes.Adapter.reserved ns node ||
        (ns.resolve p.root.span (components p)).toOption.any (fun k => marked ns k.val))
    | .typed x _ | .block x | .paren x | .access x .. => go x.val
    | .app f x => go f.val || go x.val
    | .binop x op y => go (Elaboration.operatorApp x op y)
    | .vector xs | .tuple xs => xs.any fun x => go x.val
    | .ite c x y => go c.val || go x.val || go y.val
    | .lambda ps body =>
      uses ns fuel (ps.flatMap (Pattern.Linker.names ns) ++ ls) body.val
    | .cases x arms => x.any (fun u => go u.val) || arms.any fun (p, e) =>
      uses ns fuel (Pattern.Linker.names ns p ++ ls) e.val
    | .letIn b body =>
      match b.head with
      | .value p => go b.body.val || uses ns fuel (Pattern.Linker.names ns p ++ ls) body.val
      | .function x ps => go (Elaboration.curry ps b.body).val || uses ns fuel (x.val :: ls) body.val
    | _ => false

def handles (s : Elaboration.Scope) (x : String) (rhs : Surface.Expr) (fuel : Nat) : Bool :=
  requested s x rhs && ((s.familySpecs.lookup x).any (fun v => mixed v.2) || uses s.visible fuel [] rhs.val)

def plan (t : Surface.Target) (s : Elaboration.Scope) (d : Surface.Decl) : Option (Check Publication) :=
  let fuel := 4 * d.span.stop.offset + 1
  match d.val with
  | .spec x ascii ty => do
    guard (mixed ty)
    return (signature s.visible (Classes.Adapter.proposedClass t s.visible fuel) fuel ty).map
      (fun q => names x.val ascii q.val)
  | .value (.plain _ b) => do
    let (x, rhs) ← Elaboration.bindingRhs b
    guard (handles s x.val rhs fuel)
    return .ok {families := [x.val]}
  | _ => none

/-- The source signature, the class identities and the lowered profile
must all agree, even when an open intervened. -/
structure Body (i : Site w) (s : Elaboration.Scope) (x : String) (rhs : Surface.Expr) where
  sig : Signature
  declared : ∃ ns ty, s.familySpecs.lookup x = some (ns, ty) ∧ sig.Specifies ns (i.lookup ns) ty
  frozen : i.table.lookup (s.key x) = some sig ∨ i.table.lookup (s.key x) = none ∧ sig.needs = []
  pending : s.pendingFamilies.lookup x = some sig.lower
  inhabited : ∃ ν, Satisfies sig.plain.scheme.ranges ν
  scope : Scope w
  context : scope.visible = s.visible ∧ scope.ctx = (i.inventory s.visible).context ∧ scope.table = i.table
  checked : Source.CheckedIn (resolution scope (s := sig.plain) sig.needs)
    (locals [] sig.needs) rhs.val sig.plain.scheme.body

def Body.term {i : Site w} {s x rhs} (b : Body i s x rhs) : b.sig.lower.scheme.Body w.frag :=
  abstract [] _ b.sig.needs b.checked.term

def checkBody (i : Site w) (s : Elaboration.Scope) (x : String) (rhs : Surface.Expr) (fuel : Nat)
    (nums : Numerals w.frame s.visible := .absent) : Check (Body i s x rhs) :=
  match h : s.familySpecs.lookup x with
  | none => reject rhs.span "symbolic overload needs an explicit numeric signature"
  | some (ns, ty) => do
    let ⟨q, hq⟩ ← signature ns (i.lookup ns) fuel ty
    if frozen : i.table.lookup (s.key x) = some q ∨ i.table.lookup (s.key x) = none ∧ q.needs = [] then
      if pending : s.pendingFamilies.lookup x = some q.lower then
        let some ⟨ν, ok⟩ := witness? q.plain.scheme.ranges | reject rhs.span "no witness for numeric constraints"
        let ⟨b, hb⟩ ← i.read s.visible rhs.span
        let a := q.plain.scheme.body
        let numbers : Numerals w.frame b.visible := hb.1.symm ▸ nums
        let hints : Source.Hints (resolution b (s := q.plain) q.needs) := {numeral := numbers.lift ν}
        let t ← Source.synthUsing hints (identifier b q.needs ν fuel) fuel
          (locals [] q.needs) rhs { result := some a }
        let term ← Source.requireType rhs.span a t
        return ⟨q, ⟨ns, ty, h, hq⟩, frozen, pending, ⟨ν, ok⟩, b, hb, term⟩
      else reject rhs.span "pending numeric signature changed"
    else reject rhs.span "class identities changed after numeric specification"

def Defines (T : TypeModel) (i : Site w) (s : Elaboration.Scope) (x : String)
    (rhs : Surface.Expr) (v : Frame) : Prop :=
  s.visible.constructorAt [x] = none ∧ w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none ∧
  ∃ (b : Body i s x rhs) (hd : w.types = Vector.types T) (hv : v.types = Vector.types T)
    (m : Realization (w.runtimeAt hd) b.sig.lower.scheme b.term (v.runtimeAt hv)),
    v.familyAt (s.key x) = some m.family

inductive Declaration (t : Surface.Target) (T : TypeModel) :
    Frame → Elaboration.Scope → Surface.DeclNode → Publication → Frame → Prop where
  | spec (w : World) (i : Site w) {s x ascii ty q} :
      mixed ty = true → q.Specifies s.visible (i.lookup s.visible) ty →
      Declaration t T w.frame s (.spec x ascii ty) (names x.val ascii q)
        (w.prepend (w.noteOf i.enabled (i.numeric.put (s.key x.val, q)))).frame
  | binding (w : World) (i : Site w) {s ts b x rhs v} :
      Elaboration.selected t ts = true → Elaboration.bindingRhs b = some (x, rhs) →
      Defines T i s x.val rhs v →
      Declaration t T w.frame s (.value (.plain ts b)) {families := [x.val]} v

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
