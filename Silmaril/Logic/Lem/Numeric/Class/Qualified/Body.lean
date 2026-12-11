module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Symbolic
public import Silmaril.Logic.Lem.Numeric.Adapter.Batch

/-! # Frozen length constraints and checked forwarding -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Elaboration (World Namespace Scope Key Check reject Publication)
variable {w : World} {notes : List Note} {s : Scope} {x : String} {rhs : Surface.Expr}

def lookup (ns : Namespace) (notes : List Note) (atSite : Option (Adapter.Constrained.Site w)) : Lookup where
  lengths p := do
    let k ← Classes.Adapter.classKey ns (Elaboration.components p)
    (headers notes).lookup k
  types p := atSite.bind fun i => i.lookup ns p

def names (s : Scope) (x : String) : Publication :=
  {families := [x], metadata := if (s.familySpecs.lookup x).isNone then tags x else []}

def handles (s : Scope) (x : String) (rhs : Surface.Expr) : Bool :=
  match s.familySpecs.lookup x with
  | some (_, ty) => requested ty
  | none => (s.pending.lookup x).isNone &&
    (Adapter.forwardName s.visible rhs.val).any (fun f => f.annotation.isNone && marked s.visible f.key)

def plan (t : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) :=
  match d.val with
  | .spec x ascii ty => do
    guard (requested ty)
    let fuel := 4 * d.span.stop.offset + 1
    return (read s.visible (proposed t s.visible fuel) fuel ty).map (fun q => q.val.pending x.val ascii)
  | .value (.plain _ b) => do
    let (x, rhs) ← Elaboration.bindingRhs b
    guard (handles s x.val rhs)
    return .ok (names s x.val)
  | _ => none

/-- A signed definition keeps the class identities from its specification.
An unsigned one inherits exactly the signature of a visible free head. -/
inductive Origin (w : World) (notes : List Note) (s : Scope) (x : String) (rhs : Surface.Expr)
    (q : Qualified) : Prop where
  | signed {ns ty} {atSite : Option (Adapter.Constrained.Site w)} : s.familySpecs.lookup x = some (ns, ty) →
      q.Specifies ns (lookup ns notes atSite) ty → s.pendingFamilies.lookup x = some q.lower →
      (specifications notes).lookup (s.key x) = some q → Origin w notes s x rhs q
  | forward (f : Adapter.ForwardName s.visible rhs.val) :
      s.familySpecs.lookup x = none → s.pendingFamilies.lookup x = none → s.pending.lookup x = none →
      f.annotation = none → s.visible.unavailableAt f.key = none → w.lookup f.key = none →
      (signatures notes).lookup f.key = some q →
      Elaboration.Shape.familyNotes w.rules w.notes f.key = [q.inputs] →
      (w.familyAt f.key).map Family.profile = some q.lower.profile → Origin w notes s x rhs q

/-- Compare the hidden types only after aligning their parameter spaces. -/
local instance : DecidableEq Elaboration.FamilyInputs
  | ⟨p, xs⟩, ⟨q, ys⟩ => if h : p = q then by
      subst q
      exact if e : xs = ys then .isTrue (congrArg (Elaboration.FamilyInputs.mk p) e)
        else .isFalse (fun z => e (eq_of_heq (Elaboration.FamilyInputs.mk.inj z).2))
    else .isFalse (fun e => h (congrArg Elaboration.FamilyInputs.plain e))

def origin (w : World) (atSite : Option (Adapter.Constrained.Site w)) (notes : List Note)
    (s : Scope) (x : String) (rhs : Surface.Expr) (fuel : Nat) : Check {q // Origin w notes s x rhs q} :=
  match declared : s.familySpecs.lookup x with
  | some (ns, ty) => do
    let ⟨q, h⟩ ← read ns (lookup ns notes atSite) fuel ty
    if frozen : s.pendingFamilies.lookup x = some q.lower ∧ (specifications notes).lookup (s.key x) = some q then
      return ⟨q, .signed declared h frozen.1 frozen.2⟩
    else reject rhs.span "length class constraints changed after specification"
  | none => do
    let some f := Adapter.forwardName s.visible rhs.val | reject rhs.span "expected a free family forward"
    match h : (signatures notes).lookup f.key with
    | none => reject rhs.span "missing qualified family signature"
    | some q =>
      if ok : s.pendingFamilies.lookup x = none ∧ s.pending.lookup x = none ∧ f.annotation.isNone ∧
          s.visible.unavailableAt f.key = none ∧ w.lookup f.key = none ∧
          Elaboration.Shape.familyNotes w.rules w.notes f.key = [q.inputs] ∧
          (w.familyAt f.key).map Family.profile = some q.lower.profile then
        return ⟨q, .forward f declared ok.1 ok.2.1 (Option.isNone_iff_eq_none.mp ok.2.2.1)
          ok.2.2.2.1 ok.2.2.2.2.1 h ok.2.2.2.2.2.1 ok.2.2.2.2.2.2⟩
      else reject rhs.span "conflicting length class forward"

structure Body (w : World) (notes : List Note) (s : Scope) (x : String) (rhs : Surface.Expr) where
  sig : Qualified
  source : Origin w notes s x rhs sig
  inhabited : ∃ ν, Satisfies sig.plain.scheme.ranges ν
  checked : Source.CheckedIn (resolution w notes s.visible sig.needs)
    (locals [] sig.needs) rhs.val sig.plain.scheme.body

def Body.term (b : Body w notes s x rhs) : b.sig.lower.scheme.Body w.frag :=
  abstract [] _ b.sig.needs b.checked.term

/-- Always typecheck the original RHS, including inferred forwarding. -/
def checkBody (w : World) (notes : List Note) (s : Scope) (x : String) (rhs : Surface.Expr)
    (fuel : Nat) (nums : Adapter.Numerals w.frame s.visible := .absent)
    (atSite : Option (Adapter.Constrained.Site w) := none) : Check (Body w notes s x rhs) := do
  let ⟨q, src⟩ ← origin w atSite notes s x rhs fuel
  let some ⟨ν, ok⟩ := Adapter.witness? q.plain.scheme.ranges | reject rhs.span "no witness for numeric constraints"
  let a := q.plain.scheme.body
  let hints : Source.Hints (resolution w notes s.visible q.needs) := {numeral := nums.lift ν}
  let t ← Source.synthUsing hints (identifierAt w atSite notes s.visible q.needs ν) fuel
    (locals [] q.needs) rhs {result := some a}
  let b ← Source.requireType rhs.span a t
  return ⟨q, src, ⟨ν, ok⟩, b⟩

end Silmaril.Logic.Lem.Numeric.Class.Qualified
