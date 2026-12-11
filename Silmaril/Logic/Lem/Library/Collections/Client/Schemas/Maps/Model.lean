module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Laws

/-! # Checking ground leaves and primitive interpretations of a Map development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
open Directives Recursion.Ranked
variable {t : Surface.Target} {ss : Sources}

def inputs (d : Standard.Linked t ss) (ready : d.prepared.collections?.isSome) : Input d.development.world :=
  let p := d.prepared
  let b := d.development
  let m := p.collections?.get ready
  let hd := b.files.extension.types_eq
  let align := transparent p.carriers
  let scalar := p.scalarPart p.expressionPart
  let basis := p.scalars.eq_types.symm ▸ scalar.primitives
  let eq := hd.trans p.scalars.eq_types.symm
  let lib : Library.Adapter.Imports p.types b.world eq := includeThrough (b.world.includes b.files.extension.rules_eq eq)
    (includeThrough basis (Library.Adapter.ownBasis t p.types))
  { base := p.types, same := hd.trans align
    on := by rw [b.files.extension.rules_eq]; rfl
    target := t, codec := align ▸ p.results?
    off := align ▸ Standard.partialChoices t (m.off p.types)
    has := fun o => b.files.jobs.any (installs o)
    installed := fun o has => transported align p.carriers _ _ _ _ o
      (by rw [← p.collections_eq (Option.some_get ready).symm]; exact realized d has)
    numeral := fun k =>
      letI := Scalar.types p.types
      ⟨((.app (Scalar.External.fromNumeral .nat).term (Scalar.payload k) :
        Term Scalar.fragment Fin.elim0 .nat).map lib.scalar.hom), numeral eq lib k⟩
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
  let y := field w i.on (.app g.val x)
  let _ := w.types
  have e : Equations.value y.val = Equations.value (.app f x) :=
    y.property.trans (congrFun g.property (Equations.value x))
  candidates.findSome? fun k => do
    let z := i.numeral k
    let ⟨same⟩ ← equal? i y.val z.val
    have a : i.v y.val = k := (same Fin.elim0 _).trans ((natural i.same _).trans z.property)
    return ⟨.app f x, k, ((natural i.same _).trans (e.symm.trans (natural i.same _).symm)).trans a⟩

def bit? : Raw w → Option (Atom i .bool)
  | .bool b => some ⟨.bool b, b, rfl⟩
  | _ => none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
