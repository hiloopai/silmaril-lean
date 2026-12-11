module

public import Silmaril.Logic.Lem.Standard.Defs

/-! # Explicit HOL4 interpretations of otherwise unavailable PPC operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery
open Core Elaboration

/-- Accept only a specification block with no HOL4 term representation
or source implementation. The Isabelle sibling is checked by `checkSpec`. -/
def allowed (d : Surface.Decl) : Bool :=
  match d.val with
  | .modules .. | .types .. | .spec _ none _ => true
  | .directive (.termRep .isabelle .function ..) | .directive (.termRep .ocaml .function ..) => true
  | _ => false

/-- No new primitive basis. A selected operation must realize its word
interpretation at the exact key, type and matching Isabelle source site. -/
def rules (ops : List BitOp) (p : Standard.Prepared .hol) : Rules where
  target := .hol
  declaration w s d pub v := ∃ o ∈ ops,
    let e := Symbol.compat32 o
    s.block.all allowed ∧ Origin .isabelle s e d.val ∧ pub = e.publication ∧
      w.lookup e.key = none ∧ e.Realized p.backend (Standard.wordProfile p.size) p.types v

def wordPart (p : Standard.Prepared .hol) : Component p.wordRules p.rules p.types :=
  let lib : Component p.libraryRules p.catalogues p.types :=
    Component.right (a := Standard.siteRules .hol) (b := p.libraryRules) rfl
  let keys : Component (p.printerRules.union p.wordRules p.selected.symm) p.libraryRules p.types :=
    Component.left (a := p.printerRules.union p.wordRules p.selected.symm)
      (b := Library.Collections.rules p.collections .hol) rfl
  (Component.right p.selected.symm).trans (keys.trans (lib.trans p.cataloguePart))

variable (ops : List BitOp) (p : Standard.Prepared .hol) {r : Rules}

def selected? (s : Scope) (d : Surface.Decl) : Option BitOp := do
  let .spec x none _ := d.val | none
  guard (s.path == ["BitwiseCompatibility"])
  ops.find? fun o => (Symbol.compat32 o).name == x.val

def hooks (base : Component p.rules r p.types) (own : Component (rules ops p) r p.types) :
    Hooks (some r) p.types where
  plan _ s d := (selected? ops s d).map fun o => .ok (Symbol.compat32 o).publication
  install w hr hd s d pub _ := (selected? ops s d).map fun o =>
    (checkSpec .isabelle s d).bind fun ⟨found, origin⟩ => do
    let e := Symbol.compat32 o
    if ok : o ∈ ops ∧ s.block.all allowed ∧ found = e ∧ pub = e.publication ∧ w.lookup e.key = none then
      unless w.vacant e.key do reject d.span "occupied compatibility key"
      let P := Standard.wordProfile p.size
      letI := P.types p.types
      let part := (wordPart p).trans base
      let j : Component p.wordRules r (P.types p.types) :=
        { part with primitives := p.machine.eq_types.symm ▸ part.primitives }
      let i := includeThrough (j.includes hr (hd.trans p.machine.eq_types.symm))
        (Basis.onSelf (model p.backend P p.types))
      let body := e.body.map i.hom
      let v := w.extend e.key e.scheme body
      have src : Origin .isabelle s e d.val := ok.2.2.1 ▸ origin
      have h : (rules ops p).declaration w.frame s d pub v.frame :=
        ⟨o, ok.1, ok.2.1, src, ok.2.2.2.1, ok.2.2.2.2, e.realize i⟩
      return ⟨v, .add w e.key e.scheme body ok.2.2.2.2, _, hr, own.rules.2.2.1 _ _ _ _ _ h⟩
    else reject d.span "ineligible HOL4 compatibility interpretation"

/-- Place the explicit allowlist before the type-only word policy.
Every other declaration is delegated to the original adapter. -/
def extend (inc : Component p.rules r p.types) (base : Elaboration.Adapter r p.types) :
    Elaboration.Adapter ((rules ops p).union r inc.rules.1) p.types := fun _ i =>
  let left := (Component.left (a := rules ops p) inc.rules.1).trans i
  let right := (Component.right (a := rules ops p) inc.rules.1).trans i
  (hooks ops p (inc.trans right) left).orElse (base _ right)

def adapter := extend ops p (.refl _) p.adapter

/-- Only the base policy may act on these specification jobs. -/
def Delegates {t} (p : Standard.Prepared t) (r : Rules) : Prop :=
  ∀ w s l x a (op : BitOp) v,
    let e := Symbol.compat32 op
    let d := (⟨l, .spec x none a⟩ : Surface.Decl)
    s.key x.val = e.key →
    (r.declaration w s d e.publication v ∨ ∃ cs, r.declarationStep w s d e.publication v cs) →
    (p.rules.declaration w s d e.publication v ∨ ∃ cs, p.rules.declarationStep w s d e.publication v cs)

end Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery
