module

public import Silmaril.Semantics.Domain.Order

/-! # Open implementations and recursive bodies

An implementation with ordered parameters `P` and observations `D` is a monotone
map `P →o D`. Its 2-cells are pointwise inequalities (`OrderHom.le_def`).
Vertical composition is transitivity, and horizontal composition is
`OrderHom.comp_mono`. When `D` is a complete lattice, so is `P →o D`, with
pointwise meets and joins (`OrderHom.iInf_apply`, `OrderHom.iSup_apply`).

A recursive body takes an extra argument in `D`. It may inspect the whole
candidate implementation there, including mutually dependent predicates.
-/

@[expose] public section

namespace Silmaril.Semantics.Domain.Parameterized

variable {P Q D E : Type*} [Preorder P] [Preorder Q]

/-- Translating the result of `f` gives at most the result of `g` on the
translated input. Both boundary maps are monotone. -/
def LaxSquare [Preorder D] [Preorder E] (f : P →o D) (g : Q →o E)
    (k : P →o Q) (h : D →o E) : Prop :=
  h.comp f ≤ g.comp k

/-- Unfold a recursive body at each parameter using the current approximation. -/
def step [Preorder D] (F : P × D →o D) : (P →o D) →o (P →o D) where
  toFun s := F.comp (OrderHom.id.prod s)
  monotone' _ _ h p := F.monotone ⟨le_rfl, h p⟩

/-- Solve at each parameter. Both the solver and the resulting implementation
are monotone. Only the recursive carrier must be a complete lattice. -/
def lfp [CompleteLattice D] : (P × D →o D) →o P →o D where
  toFun F := OrderHom.lfp.comp (OrderHom.curry F)
  monotone' _ _ h p := OrderHom.lfp.monotone (fun d => h (p, d))

end Silmaril.Semantics.Domain.Parameterized
