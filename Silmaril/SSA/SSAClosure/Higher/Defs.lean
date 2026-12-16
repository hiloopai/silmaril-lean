module

public import Silmaril.SSA.SSAClosure.Scope.Thms
public import Silmaril.SSA.SSAParameters.Evaluation.Thms
public import Silmaril.SSA.SSAClosure.Semantics.Thms

/-! # From literal function references to typed continuation fields -/

@[expose] public section

namespace SSA.Closure

variable {M : Schema} {R : M.T} {Γ : Ctx M.sig}

/-- Lower a returning call in CPS. Site `after` is the continuation
of this call. Its free variables are saved before entering the callee.
The callee receives its argument and the return continuation together. -/
def Body.apply {k j : M.Kind} {A : M.T} (abi : .prod A (M.code j) = M.arg k)
    (f : Ord.Val M.sig Γ (M.code k)) (a : Ord.Val M.sig Γ A)
    {E : Ctx M.sig} (after : M.Site j E) (ρ : Ren E Γ) : Body M R Γ :=
  .label after ρ (.call (f.ren Ren.wk) (abi ▸ Ord.Val.pair (a.ren Ren.wk) (.var .z)))

namespace Scope

variable {B C : Type} [Fintype B] [DecidableEq B] {N : M.sig.Ty → Type}

/-- Annotate the parameter identities of the Leißa–Griebler reference
graph with supplied types and global names. A complete list of identities
yields exactly the live fields. No function values are enumerated. -/
def fields (P : Parameters.Higher.Program B C) (all : List (Option B))
    (bind : Option B → Sigma N) (n : Option B) : List (Sigma N) :=
  (captures P.flow all n).map bind

end Scope

end SSA.Closure
