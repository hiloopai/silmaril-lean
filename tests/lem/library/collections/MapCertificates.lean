module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Thms
public import Silmaril.Logic.Lem.Shallow.Batch

/-! # Kernel conversion of Map claims with reduced imports

The numeral hook is definitionally the standard one when the carrier
equality is reflexive. Move that equality inside symbol evidence so
the checker can reduce on the prepared, extensionally equal carriers.
All other hooks are unchanged. A change in the Standard hook or its
precedence must still pass both equality proofs.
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

variable (p : Standard.Prepared t)

/-- Derive the reducible hooks by rewriting the public Standard implementation. -/
def hooks : {f // f = p.hooks} := by
  refine ⟨?_, ?_⟩
  rotate_left
  symm
  conv_lhs =>
    unfold Standard.Prepared.hooks Adapter.hooks Standard.Prepared.adapter Standard.Prepared.adapterWith
      Standard.Prepared.expressionHooks
    simp only [digits_eq]

variable {ss : Sources} (fs : Shallow.Parsed ss)
    (out : {f // f = p.hooks}) (ok : (linkFilesWith p.rules p.types out.val fs.val).toOption.isSome)

def start : Standard.Linked t ss := ⟨p, fs.link p.rules p.types out.val ok⟩

theorem start_ok {m : Standard.Profile t} (ready : Standard.prepare t fs.val (profile := m) = .ok p) :
    Standard.linkSources t ss (profile := m) = .ok (start p fs out ok) := by
  rcases out with ⟨_, rfl⟩
  exact fs.start_standard_ok ready ok

variable (d : Standard.Linked t ss) (linked : Standard.linkSources t ss
  (profile := Standard.mathematical t) = .ok d)

noncomputable def results (rows : List (Key × Bool)) :=
  let inspect := check d linked [0, 1, 2, 3, 4, 5, 7, 8, 16, 25, 36, 42]
  rows.map fun row => (inspect row.1).map (·.result)

theorem covered {rows} (h : results d linked rows = rows.map (fun row => some row.2))
    (row : Key × Bool) (mem : row ∈ rows) : ∃ c : Certificate d row.1, c.result = row.2 := by
  have obs := List.map_eq_map_iff.mp h row mem
  obtain ⟨c, _, eq⟩ := Option.map_eq_some_iff.mp obs
  exact ⟨c, eq⟩

end Silmaril.Logic.Lem.Tests.Maps
