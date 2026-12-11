module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Check
public import Silmaril.Logic.Lem.CrossTarget.Collections.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Agreement.Thms

/-! # Using installed library operations in compound named obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Compound
open Core Elaboration Library

variable {l r : World} {ss tt : Sources} {m : Bool}

/-- Construct the binding by lookup, without choosing a witness from a proof. -/
def registered? {allowed : Key → Prop}
    (eq : (Development.runtime l).reduct (toHOL : Hom (dependencies l r allowed) _) =
      (Development.runtime r).reduct toIsa)
    (k : Key) (ok : allowed k) : Option (Registered l r k) :=
  match a : l.lookup k, b : r.lookup k with
  | some ⟨s, x⟩, some ⟨t, y⟩ =>
    if h : t = s then
      let c : Binding l r allowed s := ⟨k, ok, x, h ▸ y, a, by cases h; exact b⟩
      some ⟨.ofReduct toHOL toIsa eq c, c.left, c.right⟩
    else none
  | _, _ => none

/-- Numeric operations must be admitted on both sides. In particular
the different square root conventions are excluded. -/
def number? (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle tt)
    (types : h.prepared.types = i.prepared.types)
    (on : h.prepared.reals?.isSome = i.prepared.reals?.isSome)
    (k : Key) : Option (Registered (world h) (world i) k) :=
  if ok : Library.Numbers.Agreement.admitted h i k then
    registered? (Library.Numbers.Agreement.reduct h i types on) k ok
  else none

/-- A checked installation of structural equality on both sides,
irrespective of the other interpretations. -/
def structural? (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle tt) :
    Option (Registered (world h) (world i) Library.Basic.Op.structural.key) := do
  let a ← ToIsabelle.Basic.structural? h
  let b ← ToIsabelle.Basic.structural? i
  let p : Pair (world h) (world i) := ⟨_, a.val, b.val, by
    have x := ToIsabelle.Tuple.agrees_eq (w := world h) a.property.1 a.property.2
    have y := ToIsabelle.Tuple.agrees_eq (w := world i) b.property.1 b.property.2
    exact heq_of_eq ((funext x.2).trans (funext y.2).symm)⟩
  return ⟨p, a.property.2, b.property.2⟩

private theorem value {w : World} {D : TypeModel} {s : Scheme} (e : w.types = D) (c : w.frag.Const s) :
    HEq (w.runtime s c) (w.runtimeAt e s c) := by cases e; rfl

private theorem carried {D E : TypeModel} {F : Fragment} {s : Scheme} (M : @Model D F)
    (e : D = E) (x : F.Const s) :
    HEq ((Basis.on M E).reference s ⟨x, e⟩) (M s x) := by cases e; rfl

/-- Recover the precise unnamed scalar slot in Standard's expression
adapter. The payload of an overloaded numeral lives here. -/
def scalarSymbol {t s} (d : Standard.Linked t ss) (x : Scalar.Sym s) :
    {a : (world d).frag.Const s // HEq ((world d).runtime s a) (Scalar.model d.prepared.types s x)} :=
  let p := d.prepared
  letI := p.types
  let core := (Component.left (a := p.coreRules) (b := p.termRules) rfl).trans p.expressionPart
  let owner := (Component.left (a := Library.Adapter.rules t p.types)
    (b := (Library.Lists.rules t).union (Recursion.Source.policy t) rfl) rfl).trans core
  let hd := d.development.files.extension.types_eq
  let inc := owner.includes (w := world d) d.development.files.extension.rules_eq hd
  let c : ((Library.Adapter.rules t p.types).basis p.types).frag.Const s := ⟨.inl x, p.scalars.eq_types⟩
  ⟨inc.hom s c, by
    have eq := congrFun (congrFun inc.agrees s) c
    exact (value (w := world d) hd (inc.hom s c)).trans ((heq_of_eq eq).trans
      (carried (Library.Adapter.model p.types) p.scalars.eq_types (.inl x)))⟩

private theorem scalarEq {D E : TypeModel} {s} (h : D = E) (x : Scalar.Sym s) :
    HEq (Scalar.model D s x) (Scalar.model E s x) := by cases h; rfl

/-- Match an unnamed scalar symbol only against the same constructor
and payload in the other library component. -/
def scalar {s} (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle tt)
    (types : h.prepared.types = i.prepared.types) (x : Scalar.Sym s) : Pair (world h) (world i) :=
  let l := scalarSymbol h x
  let r := scalarSymbol i x
  ⟨s, l.val, r.val, by exact l.property.trans ((scalarEq types x).trans r.property.symm)⟩

variable (d : Linked ss m) (run : linkSources ss m (profile := Standard.mathematical) = .ok d)
  (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts)

private theorem runtime {D} {w : World} (h : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt h⟩ := by cases h; rfl

include run layouts in
theorem collection_reduct :
    (Development.runtime (world d.hol)).reduct (toHOL : Hom d.collectionFragment _) =
      (Development.runtime (world d.isa)).reduct toIsa := by
  let ty := d.hol.development.files.extension.types_eq
  rw [runtime (w := world d.hol) ty, runtime (w := world d.isa) ((d.types_eq run layouts).symm.trans ty)]
  exact congrArg (Interpretation.mk _) (funext fun s => funext fun x => funext (d.collection_eq run layouts s x))

/-- Never add Map.union, ordered enumeration or a type-only alternative. -/
def collection? (o : Library.Collections.Op) :
    Option (Registered (world d.hol) (world d.isa) o.slot.key) :=
  if ok : d.uniformCollection o then
    registered? (collection_reduct d run layouts) o.slot.key ⟨o, ok, rfl⟩
  else none

end Silmaril.Logic.Lem.CrossTarget.Compound
