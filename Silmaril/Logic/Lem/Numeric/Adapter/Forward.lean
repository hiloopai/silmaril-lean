module

public import Silmaril.Logic.Lem.Numeric.Adapter.Domains
public import Silmaril.Logic.Lem.Numeric.Adapter.Resolve
public import Silmaril.Logic.Lem.Elaboration.Shape.Family
public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch

/-! # Inheriting a complete numeric profile at a free canonical reference -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (Frame World Key Namespace Check reject components simple)
open Elaboration.Shape (NameAt nameAt familyNotes)

namespace Constrained

/-- A qualified family has no single scheme in the ordinary overload view. -/
def tag (x : String) := "#numeric-qualified:" ++ x

def marked (ns : Namespace) (x : Key) : Bool :=
  Classes.Adapter.hasMetadata (x.dropLast ++ [tag (x.getLastD "")]) ns

end Constrained

/-- One distinct unannotated binder per operand, in written order.
A projection, ascription or constructor pattern cannot be contracted. -/
inductive ForwardArgs (ns : Namespace) (head : String) :
    List Surface.Pattern → List Surface.Expr → List String → Prop where
  | nil : ForwardArgs ns head [] [] []
  | cons {q x y u qs us ls} :
      simple q = some (x, none) → ns.constructorAt [x.val] = none →
      NameAt u.val y → y.rest = [] → y.root.val = x.val →
      x.val ≠ head → x.val ∉ ls → ForwardArgs ns head qs us ls →
      ForwardArgs ns head (q :: qs) (u :: us) (x.val :: ls)

def forwardArgs (ns : Namespace) (head : String) :
    (qs : List Surface.Pattern) → (us : List Surface.Expr) → Option {ls // ForwardArgs ns head qs us ls}
  | [], [] => some ⟨[], .nil⟩
  | q :: qs, u :: us =>
    match h : simple q with
    | some (x, none) => do
      let ⟨y, hy⟩ ← nameAt u.val
      let ⟨ls, hs⟩ ← forwardArgs ns head qs us
      if ok : ns.constructorAt [x.val] = none ∧ y.rest = [] ∧ y.root.val = x.val ∧
          x.val ≠ head ∧ x.val ∉ ls then
        return ⟨x.val :: ls, .cons h ok.1 hy ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 hs⟩
      else none
    | _ => none
  | _, _ => none

/-- Accumulate binders across nested lambdas. The head stays free and
the arguments exhaust the binders exactly once. -/
inductive ForwardForm (ns : Namespace) :
    List Surface.Pattern → Surface.ExprNode → Surface.Path → List String → Option Surface.Ty → Prop where
  | body {qs e p xs ls} : Classes.Adapter.Spine e p xs → ForwardArgs ns p.root.val qs xs ls →
      ForwardForm ns qs e p ls none
  | typed {qs e t p xs ls} : Classes.Adapter.Spine e.val p xs → ForwardArgs ns p.root.val qs xs ls →
      ForwardForm ns qs (.typed e t) p ls (some t)
  | lam {qs ps e p ls t} : ForwardForm ns (qs ++ ps) e.val p ls t → ForwardForm ns qs (.lambda ps e) p ls t
  | paren {qs e p ls t} : ForwardForm ns qs e.val p ls t → ForwardForm ns qs (.paren e) p ls t
  | block {qs e p ls t} : ForwardForm ns qs e.val p ls t → ForwardForm ns qs (.block e) p ls t

def forwardForm (ns : Namespace) (qs : List Surface.Pattern) :
    (e : Surface.ExprNode) → Option {u : Surface.Path × List String × Option Surface.Ty //
      ForwardForm ns qs e u.1 u.2.1 u.2.2}
  | .lambda ps e => (forwardForm ns (qs ++ ps) e.val).map fun v => ⟨v.val, .lam v.property⟩
  | .paren e => (forwardForm ns qs e.val).map fun v => ⟨v.val, .paren v.property⟩
  | .block e => (forwardForm ns qs e.val).map fun v => ⟨v.val, .block v.property⟩
  | .typed e t => do
    let ⟨(p, xs), hp⟩ ← Classes.Adapter.spine e.val
    let ⟨ls, hl⟩ ← forwardArgs ns p.root.val qs xs
    return ⟨(p, ls, some t), .typed hp hl⟩
  | e => do
    let ⟨(p, xs), hp⟩ ← Classes.Adapter.spine e
    let ⟨ls, hl⟩ ← forwardArgs ns p.root.val qs xs
    return ⟨(p, ls, none), .body hp hl⟩

/-- Look in the selected module (possibly an alias or include), then
the original owner for a spelling published separately from its family. -/
def familyMarker (ns : Namespace) (p : Surface.Path) (k : Key) : Bool :=
  let contains := fun path => (ns.moduleAt path).any fun m => m.val.symbols.families.contains k
  contains (components p).dropLast || contains k.dropLast

structure ForwardName (ns : Namespace) (e : Surface.ExprNode) where
  path : Surface.Path
  binders : List String
  annotation : Option Surface.Ty
  form : ForwardForm ns [] e path binders annotation
  key : Key
  resolves : ns.Resolves (components path) key
  marker : familyMarker ns path key = true

def forwardName (ns : Namespace) (e : Surface.ExprNode) : Option (ForwardName ns e) := do
  let ⟨(p, ls, ann), h⟩ ← forwardForm ns [] e
  let ⟨k, hk⟩ ← (ns.resolve p.root.span (components p)).toOption
  if m : familyMarker ns p k then return ⟨p, ls, ann, h, k, hk, m⟩ else none

/-- The signature is the exact installed profile, even for slots
absent from the arrow. A dictionary prefix cannot become a visible input. -/
structure Forward (w : Frame) (ns : Namespace) (e : Surface.ExprNode) (sig : Source.Signature)
    extends ForwardName ns e where
  hom : Core.Hom sig.scheme.fragment w.frag
  found : w.familyAt key = some ⟨_, _, sig.scheme, hom⟩
  exclusive : w.lookup key = none
  available : ns.unavailableAt key = none
  plain : Constrained.marked ns key = false ∧ Classes.Adapter.reserved ns (.ident path) = false
  arrows : ∃ (ds : List sig.params.Ty) (b : sig.params.Ty),
    ds.length = binders.length ∧ ds.foldr Ty.arr b = sig.scheme.body ∧
      ∀ t ∈ annotation, Source.TypeIn ns sig.params t.val b ∧ ∀ ν, TupleShape.clear (b.erase ν)

namespace Forward
variable {w : Frame} {ns : Namespace} {e : Surface.ExprNode} {sig : Source.Signature}
    (u : Forward w ns e sig)

def family : Family w.frag := ⟨_, _, sig.scheme, u.hom⟩

/-- Identity instantiation needs no solver, defaulting or numeric sample. -/
def ref : Global w.frag sig.params.types.length sig.scheme.ranges :=
  ⟨sig.scheme.body, fun ν ok => ⟨⟨_, u.family.symbol ν ok, .param⟩, Core.Ty.subst_id _⟩⟩

theorem reference : Reference w ns u.path u.ref :=
  .numeric (p := u.family) .param .var u.resolves u.found (fun _ h => h) (fun _ _ => rfl)

end Forward

/-- A family profile has positions but no lexical parameter names.
The fresh internal names cannot appear in the unannotated source. -/
def namedFamily {F : Core.Fragment} (ps : Source.Params) (f : Family F) :
    Option {u : Σ s : Source.Signature, Core.Hom s.scheme.fragment F //
      f = ⟨_, _, u.1.scheme, u.2⟩} :=
  match f with
  | ⟨n, k, s, h⟩ =>
    if ht : n = ps.types.length then
      if hw : k = ps.sizes.length then by
        subst n k
        exact some ⟨⟨⟨ps, s⟩, h⟩, rfl⟩
      else none
    else none

/-- A result ascription can retain the callee slots in order only
when it names the exact residual type with unique grouping. -/
def forwardResult (ns : Namespace) (ps : Source.Params) (b : ps.Ty) (fuel : Nat) :
    (ann : Option Surface.Ty) → Check (PLift (∀ t ∈ ann, Source.TypeIn ns ps t.val b ∧
      ∀ ν, TupleShape.clear (b.erase ν)))
  | none => .ok ⟨by simp⟩
  | some t => do
    let ⟨a, ha⟩ ← Source.lowerTypeIn ns ps fuel t
    if ok : a = b ∧ TupleShape.clear (b.erase (fun _ => 0)) then
      return ⟨by simpa only [Option.mem_def, Option.some.injEq, forall_eq'] using
        And.intro (ok.1 ▸ ha) (fun ν => (clear_erase b ν _).trans ok.2)⟩
    else reject t.span "forwarded result annotation differs from the original profile"

/-- Check the live tables after planning. Neither a stale marker nor a
qualified family with an unaccounted dictionary can authorize forwarding. -/
def forwarding (w : World) {ns e} (u : ForwardName ns e) (ps : Source.Params) (fuel : Nat) :
    Check {v : Σ sig, Forward w.frame ns e sig //
      v.2.toForwardName = u ∧ familyNotes w.rules w.notes u.key = []} :=
  let sp := u.path.root.span
  if ok : w.lookup u.key = none ∧ ns.unavailableAt u.key = none ∧
      Constrained.marked ns u.key = false ∧ Classes.Adapter.reserved ns (.ident u.path) = false then
    match h : w.familyAt u.key with
    | none => reject sp "no preceding numeric family"
    | some f => if hn : familyNotes w.rules w.notes u.key = [] then do
      let slots := fun (xs : List String) n => xs ++ (List.range (n - xs.length)).map fun i => "#" ++ toString i
      let params := Source.Params.mk (slots ps.types f.arity) (slots ps.sizes f.lengths)
      let some ⟨⟨sig, hom⟩, eq⟩ := namedFamily params f
        | reject sp "inconsistent numeric profile"
      let some ⟨(ds, b), len, arr⟩ := splitArrow u.binders.length sig.scheme.body
        | reject sp "too many forwarded numeric arguments"
      let result ← forwardResult ns sig.params b fuel u.annotation
      return ⟨⟨sig, u, hom, h.trans (congrArg some eq), ok.1, ok.2.1, ok.2.2, ds, b, len, arr, result.down⟩,
        rfl, hn⟩
    else reject sp "qualified family needs an explicit numeric signature"
  else reject sp "unavailable or qualified numeric family"

end Silmaril.Logic.Lem.Numeric.Adapter
