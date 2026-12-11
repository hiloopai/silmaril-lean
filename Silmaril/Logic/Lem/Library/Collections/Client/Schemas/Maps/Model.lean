module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Laws

/-! # Checking ground leaves and primitive interpretations of a Map development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
open Directives Recursion.Ranked
variable {t : Surface.Target} {ss : Sources}

/-- Put the carrier equality in the evidence attached to each primitive.
Casting a homomorphism across an extensional type equality can prevent
kernel reduction of the symbol comparator. -/
def scalarImports {w : World} {r : Rules} {B D : TypeModel}
    (lib : Component (Library.Adapter.rules t B) r D) (e : D = Scalar.types B)
    (hr : w.rules = some r) (hd : w.types = D) : Library.Adapter.Imports B w (hd.trans e) :=
  let f : Hom Library.Adapter.fragment w.frag := fun s c => (lib.includes hr hd).hom s ⟨c, e.symm⟩
  letI := Scalar.types B
  ⟨f, by
    cases e
    exact (includeThrough (lib.includes hr hd) (Library.Adapter.ownBasis t B)).agrees⟩

open Library.Standard.Numeral (op publishes) in
def numerals? (d : Standard.Linked t ss) :
    Option ((k : Nat) → {u : Closed d.development.world .nat // Equations.value u = k}) := do
  let p := d.prepared
  let b := d.development
  let some s := Shallow.value? b op.key op.scheme | none
  if h : s.key = op.key ∧ b.files.jobs.any publishes then
    let lib := scalarImports (p.scalarPart p.expressionPart) p.scalars.eq_types.symm
      b.files.extension.rules_eq b.files.extension.types_eq
    return fun k => ⟨_, numeral d s h.1 h.2 _ lib k⟩
  else none

def inputs (d : Standard.Linked t ss) (ready : d.prepared.collections?.isSome) : Input d.development.world :=
  let p := d.prepared
  let b := d.development
  let m := p.collections?.get ready
  let hd := b.files.extension.types_eq
  let align := transparent p.carriers
  { base := p.types, same := hd.trans align
    on := by rw [b.files.extension.rules_eq]; rfl
    target := t, codec := align ▸ p.results?
    off := align ▸ Standard.partialChoices t (m.off p.types)
    has := fun o => b.files.jobs.any (installs o)
    installed := fun o has => transported align p.carriers _ _ _ _ o
      (by rw [← p.collections_eq (Option.some_get ready).symm]; exact realized d has)
    numeral? := numerals? d
    sets := Literals.codec p b (.refl _) }

variable {w : World} (i : Input w) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Compare complete typed syntax after beta contraction. -/
def equal? (u v : Term w.frag Γ a) : Option (PLift (
    letI := types i.base
    ∀ δ ρ, u.eval i.model δ ρ = v.eval i.model δ ρ)) := do
  let _ := types i.base
  let ⟨e⟩ ← Linker.sameSyntaxWith w.symbolEq (Linker.beta u).erase (Linker.beta v).erase
  return ⟨fun δ ρ => by rw [← Linker.eval_beta i.model δ ρ u, Term.erase_injective e, Linker.eval_beta]⟩

/-- Transport a candidate back to the actual input. Reject changed
symbols, type arguments, dictionaries, and operands. -/
def fit {a : Ty 0} {α : Type} {encode : α → i.val a} (u : Raw w) (v : Read i encode) :
    Option (Read i encode) := do
  let t ← u.check Fin.elim0 a
  let ⟨eq⟩ ← equal? i t v.term
  return ⟨t, v.out, (eq Fin.elim0 _).trans v.law⟩

theorem natural {D : TypeModel} (h : w.types = D) (u : Closed w .nat) :
    @Term.value _ D _ _ (w.runtimeAt h) u Fin.elim0 = Equations.value u := by cases h; rfl

/-- Project the dictionary method before applying the payload. Only
candidate numerals whose complete scalar basis terms match are accepted. -/
def number? (candidates : List Nat) (raw : Raw w) : Option (Atom i .nat) := do
  let .app f x := raw | none
  let f ← f.check Fin.elim0 (.arr Scalar.numeral .nat)
  let x ← x.check Fin.elim0 Scalar.numeral
  let g := field w i.on f
  let y := Term.app g.val x
  let basis ← i.numeral?
  let _ := w.types
  have e : Equations.value y = Equations.value (.app f x) :=
    congrFun g.property (Equations.value x)
  candidates.findSome? fun k => do
    let z := basis k
    let ⟨same⟩ ← equal? i y z.val
    have a : i.v y = k := (same Fin.elim0 _).trans ((natural i.same _).trans z.property)
    return ⟨.app f x, k, ((natural i.same _).trans (e.symm.trans (natural i.same _).symm)).trans a⟩

def bit? : Raw w → Option (Atom i .bool)
  | .bool b => some ⟨.bool b, b, rfl⟩
  | _ => none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
