module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering
public import Silmaril.Logic.Lem.Numeric.Adapter.Position

/-! # Source typing and direct interpretation of Lem vectors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Reconstruction.Expression
open Core (Ctx TypeModel TyEnv Fragment Hom)

variable {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- A lexical length at a particular assignment. With no parameters this
is the closed position relation of the ordinary expression checker. -/
def Position (names : List String) (ν : Assignment names.length) (x : Surface.Length) (v : Nat) : Prop :=
  ∃ p, LengthOf names x.val p ∧ p.eval ν = v

/-- No fragment, primitive or proposed result term is needed to type a
vector operation. Literal children are in written order. -/
inductive Vectors (names : List String) (ν : Assignment names.length) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | bit {ls Γ b} {qs : Fin 0 → Site ps} : Vectors names ν ps ⟨ls, Γ, .lit (.bit b), Vector.bit⟩ qs
  | literal {ls Γ xs a} : Vectors names ν ps ⟨ls, Γ, .vector xs, Vector.vec a xs.length⟩
      (fun i => ⟨ls, Γ, (xs.get i).val, a⟩)
  | index {ls Γ x first a w} (i : Fin w) : Position names ν first i.val →
      Vectors names ν ps ⟨ls, Γ, .access x first none, a⟩
        (fun _ : Fin 1 => ⟨ls, Γ, x.val, Vector.vec a w⟩)
  | slice {ls Γ x first last a w count} (lo : Nat) :
      Position names ν first lo → Position names ν last (lo + count) → lo + count ≤ w →
      Vectors names ν ps ⟨ls, Γ, .access x first (some last), Vector.vec a count⟩
        (fun _ : Fin 1 => ⟨ls, Γ, x.val, Vector.vec a w⟩)

abbrev Closed := Vectors [] Fin.elim0

namespace Vectors
variable {names : List String} {ν : Assignment names.length} {F : Fragment}

/-- Shallow positional operations, using only the values of the children. -/
def value (T : TypeModel) (δ : TyEnv ps.length) :
    letI := Vector.types T
    Handler (Vectors names ν ps) (Site.Value δ)
  | _, _, _, .bit (b := b), _, _ => b
  | _, _, _, .literal, cs, ρ => fun i => cs i ρ
  | _, _, _, .index i _, cs, ρ => cs 0 ρ i
  | _, _, _, .slice lo _ _ fits, cs, ρ => fun j => cs 0 ρ (Pattern.sliceIndex lo _ fits j)

/-- The same operations on Core terms, for any embedding of the primitives. -/
def code (f : Hom Vector.fragment F) : Handler (Vectors names ν ps) (Site.Code F)
  | _, _, _, .bit (b := b), _ => (Vector.bitLit b).map f
  | _, _, _, .literal (xs := xs) (a := a), cs => Vector.build f a xs.length cs
  | _, _, _, .index i _, cs => .app ((Vector.get _ _ i).map f) (cs 0)
  | _, _, _, .slice lo _ _ fits, cs => .app ((Vector.sub _ _ lo _ fits).map f) (cs 0)

end Vectors
end Silmaril.Logic.Lem.Numeric.Source.Meaning
