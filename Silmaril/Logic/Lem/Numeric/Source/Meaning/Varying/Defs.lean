module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.References

/-! # Vary the interpretation after reading symbolic Lem source -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Elaboration (Frame Namespace)
open Core (Model TypeModel)
open Reconstruction.Expression

abbrev Incoming (w : Frame) := @Model w.types w.frag

variable {w : Frame} {ns : Namespace} {T : TypeModel} {s : Signature}
abbrev atModel {D : TypeModel} (hd : w.types = D) (M : Incoming w) : @Model D w.frag := hd ▸ M

/-- A converted numeral is inserted as a single leaf whose last argument
is a closed scalar payload. Pin just that symbol and the data operations
for projecting the selected dictionary. Its fields can vary. This is a
sufficient syntactic test, also applied to other leaves of that shape. -/
def payload (w : Frame) (M : Incoming w) {n d} : Core.Linked w.frag n d → Prop
  | .app _ (.global r) => r.scheme = ⟨0, Library.Scalar.numeral⟩ →
    M _ r.sym = w.runtime _ r.sym ∧
      @Model.reduct w.types _ _ w.data M = @Model.reduct w.types _ _ w.data w.runtime
  | _ => True

/-- A global leaf imposes no condition, even if its result is a numeral.
Inspect the inserted terms at the actual size, including under binders. -/
def payloads (w : Frame) (M : Incoming w) {n k} {cs : List (Constraint k)}
    (ν : Assignment k) (ok : Satisfies cs ν) :
    {d : Nat} → {Γ : Context n k d} → {a : Ty n k} → Expr w.frag cs Γ a → Prop
  | _, _, _, .primitive r => M _ (r ν).val.sym = w.runtime _ (r ν).val.sym
  | _, _, _, .leaf t => payload w M (t ν ok).erase
  | _, _, _, .lam t | _, _, _, .convert t _ => payloads w M ν ok t
  | _, _, _, .app f x => payloads w M ν ok f ∧ payloads w M ν ok x
  | _, _, _, .literal _ xs => ∀ i, payloads w M ν ok (xs i)
  | _, _, _, .index xs .. | _, _, _, .slice xs .. => payloads w M ν ok xs
  | _, _, _, .size .. | _, _, _, .bit .. | _, _, _, .cond .. | _, _, _, .pair .. => True

def data (w : Frame) (M : Incoming w) : Prop :=
  @Model.reduct w.types _ _ w.data M = @Core.Data.model w.types

variable {ν : Assignment s.params.sizes.length} {X : Forms s.params.types}

/-- The existential is outside the quantifier over lexical models. The
extension can interpret its tags using the incoming table too. -/
def Reads (hd : w.types = Vector.types T) (ns : Namespace)
    (ok : Satisfies s.scheme.ranges ν) (P : Incoming w → Prop)
    (μ : Incoming w → Meanings (Vector.types T) X)
    (ls : Locals s) (e : Surface.ExprNode) {a : s.params.Ty}
    (u : Expr w.frag s.scheme.ranges (ctx ls) a) : Prop :=
  letI := Vector.types T
  ∃ t : Tree w.lookup ns s.params.types (profile ns s ν (references w ns s ν X))
      (names ls) (context ν ls) e (a.erase ν),
    ∀ M, P M → payloads w M ν ok u → ∀ δ ρ,
      t.denote (atModel hd M) δ (direct ok (valuesAt hd M ok (μ M)) δ) (env ν δ ls ρ) =
        u.eval (atModel hd M) ν ok δ ρ

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
