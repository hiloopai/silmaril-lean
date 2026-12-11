module

public import Silmaril.Logic.Isabelle.Logics.ILL.Defs

/-! # Uniform replacements for the unconstrained symbols of Isabelle2026 ILL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

/-- Neither 1 nor I occurs as a principal constant of any rule. -/
structure Substitution where
  atom : ℕ → Formula := .atom
  top : Formula := .top
  eye : Formula := .eye

namespace Substitution

def form (σ : Substitution) : Formula → Formula
  | .atom i => σ.atom i
  | .top => σ.top
  | .eye => σ.eye
  | .zero => .zero
  | .tens a b => .tens (σ.form a) (σ.form b)
  | .limp a b => .limp (σ.form a) (σ.form b)
  | .lconj a b => .lconj (σ.form a) (σ.form b)
  | .ldisj a b => .ldisj (σ.form a) (σ.form b)
  | .bang a => .bang (σ.form a)

def judgment (σ : Substitution) : Judgment → Judgment
  | .seq g a => .seq (g.map σ.form) (σ.form a)
  | .ctx f g => .ctx (f.map σ.form) (g.map σ.form)
  | .prom g h a => .prom (g.map σ.form) (h.map σ.form) (σ.form a)

end Substitution
end Silmaril.Logic.Isabelle.Logics.ILL
