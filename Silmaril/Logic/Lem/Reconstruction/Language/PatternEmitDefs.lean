module

public import Silmaril.Logic.Lem.Reconstruction.Language.Emission
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternThms

/-! # Source coverage and the implementation of one pattern form -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core Elaboration Expression
open Pattern.Source (toScope atScope)
open Pattern.Linker (scope)
variable {D : TypeModel} {ps : List String} {δ : TyEnv ps.length} {ns : Namespace}
    {sizes : List (String × Nat)} {values : List (Key × Scheme)} {notes : Notes} {l : Pattern.Locals ps.length}
    {a : Ty ps.length} {rows : Pattern.Expression.Rows}

def Arms.Hits (A : Arms ns ps sizes l a rows values notes) (ops : @Ops D _ δ)
    (ρ : Env δ l.ctx) (x : Val δ a) : Prop :=
  ∃ i σ, (A.pat i).match? ops x l ρ = some σ

/-- A local binding requires a hit at its initializer in each outer
environment. Cases and functions require coverage of the argument type. -/
def onInput {n} (e : Surface.ExprNode) (src : Surface.Expr) (qs : Fin n → Site ps)
    (hit : @Env _ _ D δ l.ctx → Val δ a → Prop)
    (bs : ∀ i, Site.Value δ (Fin.cons (α := fun _ => Site ps) (atScope l src a) qs i)) : Prop :=
  match e with
  | .letIn .. => ∀ ρ, hit ρ (bs 0 (toScope (scope _).property δ ρ))
  | _ => ∀ ρ x, hit ρ x

def covered (ops : @Ops D _ δ) : ∀ {q n} {qs : Fin n → Site ps},
    Form ns ps sizes values notes q qs → (∀ i, (qs i).Value δ) → Prop
  | _, _, _, .input (e := e) _ _ A, bs =>
    onInput e _ _ (A.Hits ops) bs
  | _, _, _, .function _ _ _ A, _ => ∀ ρ x, A.Hits ops ρ x

variable {O : @Pattern.Observations D} {w : World} {g : Store} {M : @Model D w.frag}
    {c : Demand} {R : Pattern.Resolver M c.params.length} {q : Site c.params}
    {n : Nat} {qs : Fin n → Site c.params}

def step (p : Form ns c.params c.sizes g.values g.ordinary q qs) (t : Pattern.Source.Form R q qs)
    (lists : Pattern.Includes M Lists.model) : Step w (c.forms g ns) q qs :=
  ⟨.inl p, Pattern.Source.code lists t⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
