module

public import Silmaril.Logic.Lem.Reconstruction.Language.Emission

/-! # Ordinary operands and symbols for a fresh definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression
variable {w : World} {g : Store} {ns : Namespace} {ps : List String}

namespace Ordinary

abbrev Tree (c : Demand) (g : Store) (ns : Namespace) (e : Surface.ExprNode) :=
  Expression.Tree g.lookup ns c.params (ordinary c.params) c.locals c.ctx e c.type

def lift {X : Forms ps} : Forms.Map (ordinary ps) X := fun op => nomatch op

def checked {c e} (t : Tree c g ns e) (f : Symbols g w) :
    Checked w ns c.params c.locals c.ctx e c.type :=
  let u := t.linkSymbols f.found
  ⟨u.emit noForms, u.ordinary_lowers⟩

end Ordinary

/-- A plain declaration leaves all registrations, widths and factory
priorities unchanged. -/
def Qualified.Slot.prior {vs} : {s : Scheme} → Qualified.Slot (g.add vs) s → Qualified.Slot g s
  | _, .value k q h => .value k q h
  | _, .method c i h => .method c i h
  | _, .factory k p h => .factory k p h
  | _, .family k q h ν ok => .family (g := g) k q h ν ok
  | _, .lengthFactory k c u h a => .lengthFactory k c u h a

/-- Resolve the new key to the right injection. All other identities
retain their old symbols on the left. -/
def Symbols.extendPlain (f : Symbols g w) (k : Key) (s : Scheme) :
    Hom (g.add [(k, s)]).frag (w.frag.sum (single s)) := fun r x =>
  if eq : x.val = k then
    have same : s = r := by simpa [Store.known, Store.add, List.lookup, eq] using x.property
    .inr (same ▸ Single.fresh)
  else
    have known : g.known x.val r := by
      simpa [Store.known, Store.add, List.lookup, beq_eq_false_iff_ne.mpr eq] using x.property
    .inl (f.plain r ⟨x.val, known⟩)

end Silmaril.Logic.Lem.Reconstruction.Language
