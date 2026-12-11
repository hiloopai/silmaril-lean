module

public import Silmaril.Logic.Lem.Numeric.Adapter.Match
public import Silmaril.Logic.Lem.Numeric.Adapter.Numeral
public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch

/-! # Canonical references inside a size-polymorphic body -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Key Frame Namespace Check reject components)

namespace Constrained

/-- A qualified family has no single scheme in the ordinary overload view. -/
def tag (x : String) := "#numeric-qualified:" ++ x

def marked (ns : Namespace) (x : Key) : Bool :=
  Classes.Adapter.hasMetadata (x.dropLast ++ [tag (x.getLastD "")]) ns

end Constrained

variable {n k : Nat} {cs : List (Constraint k)}

/-- This relation fixes the actual Core symbol at *every* caller assignment.
It does not refer to slot collection, the solver or the resolution algorithm. -/
inductive Reference (w : Frame)
    (ns : Namespace) (path : Surface.Path) (g : Global w.frag n cs) : Prop where
  | ordinary {x e} (τ : Fin e.1.arity → Ty n k) :
      ns.Resolves (components path) x → w.lookup x = some e →
      (∀ ν ok, (g.atSize ν ok).val = ⟨e.1, e.2, fun i => (τ i).erase ν⟩) →
      Reference w ns path g
  | numeric {x p} (τ : Fin p.arity → Ty n k) (σ : Fin p.lengths → Core.NumExpr k) :
      ns.Resolves (components path) x → w.familyAt x = some p →
      (valid : ∀ ν, Satisfies cs ν → Satisfies p.scheme.ranges (fun i => (σ i).eval ν)) →
      (∀ ν ok, (g.atSize ν ok).val = ⟨_, p.symbol _ (valid ν ok), fun i => (τ i).erase ν⟩) →
      Reference w ns path g

/-- The indexed case carries the grouped declaration of the very
symbol being used. Tuple keys never enter the native fragment. -/
inductive KeyReference (w : Frame) (ns : Namespace) (path : Surface.Path) :
    Global w.frag n cs → Ty n k → Prop where
  | plain {g} : Reference w ns path g →
      (∀ ν ok, TupleShape.clear (g.atSize ν ok).val.scheme.body) → KeyReference w ns path g g.type
  | member {x m} (b : Elaboration.Shape.IndexedMember)
      (hom : Core.Hom (Scheme.mk [] b.body).fragment w.frag)
      (τ : Fin b.parent.arity → Ty n k) (σ : Fin b.parent.numArity → Core.NumExpr k) {valid} :
      ns.Resolves (components path) x → ns.constructorAt (components path) = some x →
      w.lookup x = none → ns.ContainsModule (components path).dropLast m →
      m.symbols.indexedConstructors.lookup x = some b →
      w.familyAt x = some ⟨_, _, ⟨[], b.body⟩, hom⟩ →
      (∀ i, TupleShape.Symbolic.Ordinary (τ i)) →
      KeyReference w ns path (Family.global ⟨_, _, ⟨[], b.body⟩, hom⟩ τ σ valid)
        (b.key.val.subst τ σ)

def resolution (w : Frame)
    (ns : Namespace) (s : Source.Signature) : Source.Resolution w.frag s :=
  { ns, valid := KeyReference w ns, numeral := Lifted w ns, full := Source.Quantifiers.Faithful w.runtime }

def memberReference (w : Frame) (ns : Namespace) (s : Source.Signature)
    (path : Surface.Path) (ex : Source.Expected s.params.Ty) {x : Key} (f : Family w.frag)
    (hx : ns.Resolves (components path) x) (hf : w.familyAt x = some f) :
    Check (Source.Named (resolution w ns s) path) := do
  let sp := path.root.span
  if h : ns.constructorAt (components path) = some x ∧ w.lookup x = none then
    let some ⟨m, hm⟩ := ns.moduleAt (components path).dropLast | reject sp "unknown constructor scope"
    match hb : m.symbols.indexedConstructors.lookup x with
    | none => reject sp "missing symbolic constructor scheme"
    | some b =>
      let scheme : Scheme _ _ := ⟨[], b.body⟩
      let some ⟨hom, eq⟩ := f.atProfile ⟨_, _, scheme⟩ | reject sp "symbolic constructor profile mismatch"
      let u ← select scheme s.scheme.ranges (observe b.body ex) sp
      if ordinary : ∀ i, TupleShape.Symbolic.Ordinary (u.types i) then
        let g := Family.global ⟨_, _, scheme, hom⟩ u.types u.sizes u.admitted
        return ⟨g, some (b.key.val.subst u.types u.sizes),
          .member b hom _ _ hx h.1 h.2 hm hb (hf.trans (congrArg some eq)) ordinary⟩
      else reject sp "reserved type argument"
  else reject sp "missing grouping of symbolic family"

/-- A reserved ordinary symbol may have a different source scheme.
Sized constructors, in contrast, are published in the family table. -/
def resolveGuarded (w : Frame) (ns : Namespace) (s : Source.Signature)
    (reserved : Surface.Path → Bool) :
    Source.Resolve (resolution w ns s) := fun path ex => do
  let sp := path.root.span
  let ⟨x, hx⟩ ← ns.resolve sp (components path)
  match h : w.familyAt x with
  | some p =>
    if Constrained.marked ns x then reject sp "qualified family requires dictionary selection"
    if clear : TupleShape.clear (p.scheme.body.erase (fun _ => 0)) then
      let inst ← select p.scheme s.scheme.ranges (observe p.scheme.body ex) sp
      let g := p.global inst.types inst.sizes inst.admitted
      return ⟨g, none, .plain (.numeric inst.types inst.sizes hx h inst.admitted (fun _ _ => rfl))
        (fun _ _ => (TupleShape.Symbolic.clear_erase _ _ _).trans clear)⟩
    else memberReference w ns s path ex p hx h
  | none =>
    if reserved path then reject sp "reserved ordinary symbol in numeric body"
    match he : w.lookup x with
    | none => reject sp s!"no preceding definition of {repr x}"
    | some e =>
      let scheme : Scheme e.1.arity 0 := ⟨[], Ty.ofCore .param e.1.body⟩
      let inst ← select scheme s.scheme.ranges (observe scheme.body ex) sp
      let g := Global.ofEntry e inst.types
      if clear : TupleShape.clear e.1.body then
        return ⟨g, none, .plain (.ordinary inst.types hx he (fun _ _ => rfl)) (fun _ _ => clear)⟩
      else reject sp "missing grouping of ordinary symbol in numeric body"

def resolve (w : Frame) (ns : Namespace) (s : Source.Signature) :
    Source.Resolve (resolution w ns s) :=
  resolveGuarded w ns s (fun _ => false)

end Silmaril.Logic.Lem.Numeric.Adapter
