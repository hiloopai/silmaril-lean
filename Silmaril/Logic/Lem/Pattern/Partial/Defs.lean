module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Pattern.Optional.Thms

/-! # An optional total interpretation of explicit Lem matches -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial
open Core Elaboration Linker

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n : Nat} {l : Locals n} {a r : Ty n}

/-- `miss` is used exactly when no source row matches. A successful row
may itself return that value, so equality with it cannot detect failure. -/
def Returns (δ : TyEnv n) (ρ : Env δ l.ctx) (x : Val δ a) (cs : List (Clause M l a r))
    (miss y : Val δ r) : Prop :=
  (∃ i, First δ ρ x cs i y) ∨ ((¬ ∃ c ∈ cs, ∃ σ, c.pat.Matches δ x l ρ σ) ∧ y = miss)

/-- Preserve covered code, including its unreachable branch. Otherwise
use the existing empty-list selector at the result type. -/
def atInput (R : Resolver M n) (L : Includes M Lists.model)
    (u : Term F l.ctx a) (cs : List (Clause M l a r)) : Term F l.ctx r :=
  (compileTotal? R.data u cs).getD
    (compile R.data u (Optional.defaultTerm R.data L R.primitives r) cs).value

/-- The extra rule is confined to nonempty explicit matches. All original
arms, including shadowed ones, require a lowering in the correct scope. -/
def Step (P : Profile) (f : Frame) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) (r : Ty ps.length) (t : Term f.frag Γ r) (children : List (Premise f.frag ps)) : Prop :=
  letI := f.types
  ∃ (src : Surface.Expr) (rows : Expression.Rows), e = .cases (some src) rows ∧ rows ≠ [] ∧
    TupleArity.Consistent rows.arities ∧
    ∃ (lib : Imports f) (h : P.Evidence f) (l : Locals ps.length) (s : SameScope l ls Γ)
      (a : Ty ps.length) (u : Term f.frag l.ctx a)
      (cs : List (@Clause f.types (P.observations h) _ _ f.runtime l a r)),
      Aligned (P.resolver h lib ns ps) rows cs ∧ children = child l src u :: bodies rows cs ∧
      ∀ δ ρ, Returns δ ρ (u.eval f.runtime δ ρ) cs (r.denote δ).point ((s.inward t).eval f.runtime δ ρ)

/-- Keep the primitive basis, notes, declaration rules and all other hooks. -/
def rules (P : Profile) (q : Rules) : Rules :=
  { q with step := fun f ns ps ls Γ e r t cs =>
      q.step f ns ps ls Γ e r t cs ∨ Step P f ns ps ls Γ e r t cs }

def component (P : Profile) (q : Rules) (D : TypeModel) : Component q (rules P q) D :=
  ⟨⟨rfl, by intros; assumption, by intros; assumption, by intros; left; assumption⟩,
    by intros; assumption, .id, ⟨Hom.id _, rfl⟩⟩

end Silmaril.Logic.Lem.Pattern.Partial
