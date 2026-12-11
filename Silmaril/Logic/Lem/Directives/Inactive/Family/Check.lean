module

public import Silmaril.Logic.Lem.Directives.Inactive.Family.Defs

/-! # Symbolic checking in the preceding class and numeric environments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Family
open Elaboration CrossTarget
open Numeric.Adapter.Constrained (locals resolution identifier)
variable {ss : Sources} {t : Surface.Target}

instance {d : Spine t ss} {path l} (s : Inactive.Site d path l) (k) (q) :
    Decidable (Prior s k q) := by unfold Prior; infer_instance

def checkBody {w} (scope : Numeric.Adapter.Constrained.Scope w) (q : Numeric.Adapter.Constrained.Signature)
    (ν : Numeric.Assignment q.plain.params.sizes.length) (fuel : Nat) (closed : Surface.Expr) :
    (u : Input) → Check (u.Checked scope q closed)
  | .inline .. => do
    let v ← Numeric.Source.synthUsing {} (identifier scope q.needs ν fuel) fuel
      (locals [] q.needs) closed {result := some q.plain.scheme.body}
    Numeric.Source.requireType closed.span q.plain.scheme.body v
  | .rep _ _ xs e =>
    Linker.Sized.operand {} (identifier scope (s := q.plain) ⟨[]⟩ ν fuel) fuel e xs [] q.plain.scheme.body

def check (d : Spine t ss) (path : Key) (l : Surface.Span) (u : Input) (fuel := 512) :
    Check (Body d path l u) := do
  let a ← locate d path l fuel
  let ⟨e⟩ ← (request a u).map ULift.up
  let ⟨⟨q, hq⟩⟩ ← (original a e.key fuel).map ULift.up
  if valid : Prior a e.key q ∧ declared d.development e.key = some (.family q.lower.profile) then
    let shape := q.plain.scheme.body.erase (fun _ => 0)
    if ok : Replacement.quoted e.rhs = false ∧ e.count ≤ Directives.arity shape ∧ TupleShape.clear shape then
      let some ⟨ν, admitted⟩ := Numeric.Adapter.witness? q.plain.scheme.ranges
        | reject l "no witness for family ranges"
      let ⟨⟨s, hs⟩⟩ ← ((context a).read a.scope.visible l).map ULift.up
      let ⟨b⟩ ← (checkBody s q ν fuel e.rhs u).map ULift.up
      return ⟨a, e, ok.1, q, hq, valid.1, valid.2, ok.2.1, ok.2.2, ⟨ν, admitted⟩, s, hs, b⟩
    else reject l "invalid family arity, quotation or ambiguous tuple"
  else reject l "excluded alternative needs the original numeric family"

variable (h : Spine .hol ss) (i : Spine .isabelle ss)

abbrev Pair (path : Key) (l : Surface.Span) (u : Input) :=
  {p : Body h path l u × Body i path l u //
    p.1.source.key = p.2.source.key ∧ p.1.sig = p.2.sig ∧ sameScope p.1.scope.visible p.2.scope.visible ∧
      p.1.scope.table = p.2.scope.table ∧ p.1.scope.ctx.factories = p.2.scope.ctx.factories}

attribute [local instance] Private.profileEq

def checkPair (path : Key) (l : Surface.Span) (u : Input) : Check (Pair h i path l u) := do
  let a ← check h path l u
  let b ← check i path l u
  if ok : a.source.key = b.source.key ∧ a.sig = b.sig ∧ sameScope a.scope.visible b.scope.visible ∧
      a.scope.table = b.scope.table ∧ a.scope.ctx.factories = b.scope.ctx.factories then
    return ⟨(a, b), ok⟩
  else reject l "different excluded family profiles, scopes or prior instances"

end Silmaril.Logic.Lem.Directives.Inactive.Family

namespace Silmaril.Logic.Lem.Directives.Inactive
open Elaboration CrossTarget
variable {ss : Sources} (h : Spine .hol ss) (i : Spine .isabelle ss)

abbrev InlinePair (k : Key) (l : Surface.Span) (ts : Surface.Targets) (b : Surface.Binding Surface.Expr) :=
  Pair h i k l ts b ⊕ Family.Pair h i k l (.inline ts b)

def checkInlinePair (k : Key) (l : Surface.Span) (ts : Surface.Targets) (b : Surface.Binding Surface.Expr) :
    Check (InlinePair h i k l ts b) :=
  match checkPair h i k l ts b with
  | .ok p => .ok (.inl p)
  | .error err =>
    if ((bindingRhs b).map fun v => (h.world.familyAt (Family.primaryKey h k v.1.val)).isSome).getD false then
      (Family.checkPair h i k l (.inline ts b)).map Sum.inr
    else .error err

variable {t : Surface.Target} (d : Spine t ss)

def InlineChecked (p : Key × Surface.Decl) : Prop :=
  Covered d p ∨ ∃ ts b, p.2.val = .value (.inline ts b) ∧
    Nonempty (Family.Body d p.1 p.2.span (.inline ts b))

def checkInlineAt (p : Key × Surface.Decl) : Check (PLift (InlineChecked d p)) :=
  match checkOne d p with
  | .ok c => .ok ⟨.inl c.down⟩
  | .error err =>
    match eq : p.2.val with
    | .value (.inline ts b) =>
      (Family.check d p.1 p.2.span (.inline ts b)).map fun v => ⟨.inr ⟨ts, b, eq, ⟨v⟩⟩⟩
    | _ => .error err

end Silmaril.Logic.Lem.Directives.Inactive
