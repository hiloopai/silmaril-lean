module

public import Silmaril.Logic.Lem.Pattern.Partial.Parameter.Defs

/-! # A point on a miss in an original Lem `function` expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Function
open Core Elaboration Linker
open Expression (packed pack Rows)

/-- One argument, even when a row has several tuple components.
Each original body has a separate premise in the pattern's scope. -/
inductive Step (P : Profile) (f : Frame) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) : Surface.ExprNode → (b : Ty ps.length) →
    Term f.frag Γ b → List (Premise f.frag ps) → Prop where
  | cases (rows : Rows) (nonempty : rows ≠ [])
      (lib : Imports f) (ev : P.Evidence f) (l : Locals ps.length) (s : SameScope l ls Γ)
      (ts : Ctx ps.length 1) (b : Ty ps.length)
      (cs : List (@Clause f.types (P.observations ev) _ _ f.runtime l (packed ts) b))
      (u : Term f.frag Γ (Ty.arrows ts b)) :
      Aligned (P.resolver ev lib ns ps) rows cs → TupleArity.Consistent rows.arities →
      (letI := f.types
       ∀ δ ρ xs, Returns δ ρ (pack δ ts xs) cs (b.denote δ).point
         (Curried.uncurry δ ts b ((s.inward u).eval f.runtime δ ρ) xs)) →
      Step P f ns ps ls Γ (.cases none rows) _ u (bodies rows cs)

def rules (P : Profile) (q : Rules) : Rules :=
  { q with step := fun f ns ps ls Γ e r t cs =>
      q.step f ns ps ls Γ e r t cs ∨ Step P f ns ps ls Γ e r t cs }

def component (P : Profile) (q : Rules) (D : TypeModel) : Component q (rules P q) D :=
  ⟨⟨rfl, by intros; assumption, by intros; assumption, by intros; left; assumption⟩,
    by intros; assumption, .id, ⟨Hom.id _, rfl⟩⟩

end Silmaril.Logic.Lem.Pattern.Partial.Function
