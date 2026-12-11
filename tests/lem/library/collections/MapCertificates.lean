module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Thms
public import Silmaril.Logic.Lem.Shallow.Batch

/-! # Kernel conversion of Map claims with reduced imports

The numeral and scalar literal hooks reduce to the Standard hooks
when the carrier equality is reflexive. Move that equality inside symbol evidence so
the checker can reduce on the prepared, extensionally equal carriers.
For a Boolean endofunction, pass literal type constructors to the
operand check. Prove equality with Standard before linking.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Tests.Maps
open Core Elaboration Library.Collections.Client.Schemas.Maps
variable {t : Surface.Target} {r : Rules} {B D : TypeModel}
    (scalar : Component (Library.Adapter.rules t B) r D) (eq : D = Library.Scalar.types B)

open Classes.Adapter in
def digits (cls : Component (Classes.Adapter.rules t) r D) (fuel : Nat) : Hooks (some r) D where
  expression w hr hd ns ps _ ls Γ e hint :=
    match e with
    | ⟨span, .lit (.num _ k)⟩ => some <| do
      let some a := hint | Elaboration.reject span "numeric literal needs a determined type"
      let lib := scalarImports scalar eq hr hd
      let ctx := (inventory (cls.readNotes hr) ns).context
      let ⟨u, h⟩ ← convert ctx ns lib (dictionaries ls Γ) span fuel k a
      return ⟨a, Checked.adapt u hr (cls.rules.2.1 _ _ ps ls _ _ _ _ (.numeral w hr cls.notes lib h))⟩
    | _ => none

theorem digits_eq (cls : Component (Classes.Adapter.rules t) r D) (k : Nat) :
    Classes.Adapter.numerals cls scalar eq k = digits scalar eq cls k := by cases eq; rfl

/-- Preserve the literal in the unselected failwith branch. -/
def library (eq : D = Library.Scalar.types B) : Adapter (Library.Adapter.rules t B) D :=
  fun r i =>
    let k := (Standard.atCarriers (Library.Adapter.adapter t B) eq.symm).val r i
    {k with expression w hr hd ns ps _ ls Γ e _ :=
      if !Library.Adapter.reserved e.val then none else some do
        let ⟨⟨a, u⟩, hu⟩ ← Library.Adapter.lowerLiteral w (scalarImports i eq hr hd) Γ e
        let proof := i.rules.2.1 w.frame ns ps ls Γ e.val a u ⟨hd.trans eq, hu⟩
        return ⟨a, Checked.adapt u hr proof⟩ }

theorem library_eq (t : Surface.Target) (e : Library.Scalar.types B = D) :
    (Standard.atCarriers (Library.Adapter.adapter t B) e).val = library e.symm := by cases e; rfl

theorem prepared_eq (p : Standard.Prepared t) : p.library.val = library p.scalars.eq_types.symm :=
  library_eq t p.scalars.eq_types

open Classes.Adapter in
/-- Avoid carrying the entire inferred Boolean arrow into the checks
of nested operands. Retain the original answer at every other type. -/
def compactArrow (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (ctx : Context) (fuel : Nat) (f x : Surface.Expr) (hint : Option (Ty ps.length)) :=
  let q := mixedArrow w ns ps ls Γ ctx fuel f x hint
  if q = some (.bool, .bool) then some (.bool, .bool) else q

theorem mixedArrow_eq : @Classes.Adapter.mixedArrow = @compactArrow := by
  funext w ns ps ls Γ ctx fuel f x hint
  dsimp only [compactArrow]; split <;> first | assumption | rfl

variable (p : Standard.Prepared t)

/-- Derive the reducible hooks by rewriting the public Standard implementation. -/
def hooks : {f // f = p.hooks} := by
  refine ⟨?_, ?_⟩
  rotate_left
  symm
  conv_lhs =>
    unfold Standard.Prepared.hooks Adapter.hooks Standard.Prepared.adapter Standard.Prepared.adapterWith
      Standard.Prepared.expressionHooks Standard.Prepared.libraryDispatch
    simp only [digits_eq, prepared_eq]
    unfold Classes.Adapter.hooks Classes.Adapter.expressionKeys Classes.Adapter.expressionWith Classes.Adapter.mixedApp
    simp only [mixedArrow_eq]

variable {ss : Sources} (fs : Shallow.Parsed ss)
    (out : {f // f = p.hooks}) (ok : (linkFilesWith p.rules p.types out.val fs.val).toOption.isSome)

def start : Standard.Linked t ss := ⟨p, fs.link p.rules p.types out.val ok⟩

theorem start_ok {m : Standard.Profile t} (ready : Standard.prepare t fs.val (profile := m) = .ok p) :
    Standard.linkSources t ss (profile := m) = .ok (start p fs out ok) := by
  rcases out with ⟨_, rfl⟩
  exact fs.start_standard_ok ready ok

variable (d : Standard.Linked t ss) (linked : Standard.linkSources t ss
  (profile := Standard.mathematical t) = .ok d)

noncomputable def results (candidates : List Nat) (rows : List (Key × Bool)) :=
  let inspect := check d linked candidates
  rows.map fun row => (inspect row.1).map (·.result)

theorem covered {candidates rows} (h : results d linked candidates rows = rows.map (fun row => some row.2))
    (row : Key × Bool) (mem : row ∈ rows) : ∃ c : Certificate d row.1, c.result = row.2 := by
  have obs := List.map_eq_map_iff.mp h row mem
  obtain ⟨c, _, eq⟩ := Option.map_eq_some_iff.mp obs
  exact ⟨c, eq⟩

end Silmaril.Logic.Lem.Tests.Maps
