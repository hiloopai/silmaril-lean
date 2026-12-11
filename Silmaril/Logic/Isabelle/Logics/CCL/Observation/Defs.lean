module

public import Silmaril.Logic.Isabelle.Logics.CCL.Programs.Thms

/-! # Contextual approximation by convergence in CCL -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

def Terminates (t : Term) : Prop := ∃ v, Eval t v

/-- An independent test using just termination in unary program contexts. -/
def Contextual (s t : Term) : Prop :=
  ∀ b : Body, ∀ c, Terminates (b.call c s) → Terminates (b.call c t)

/-- A closed program embedded in a context, with no free slots. -/
def Term.embed : Term → Body
  | .bit b => .bit b
  | .pair x y => .pair x.embed y.embed
  | .app x y => .app x.embed y.embed
  | .lam b e => .lam b e.embed
  | .cases t d e p l c => .cases t.embed d.embed e.embed p l c.embed

end Silmaril.Logic.Isabelle.Logics.CCL
