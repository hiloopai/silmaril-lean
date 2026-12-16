module

public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/FlipAx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# `flip` in the standard model (notes/concurrent/ghost.md, "The operations")

The designated action of choice of the standard model is `SEOp.flip`.  Its region axioms
`flip-discard`, `flip-swap`, `flip-assoc`, `flip-commute` hold in every model (`Conc/Flip.lean`)
and are constructors of `Std.ax` (`Std/AxAgree.lean`).  Here is what is particular to the
standard signature, where the result of `flip` is of type `1 + 1` by definition:

* `agreeAt_flipNot`: `flip-swap` with a variable, `let b = flip(); r = let b = flip(); r[b̄/b]`.
  `flipNot` is `b̄`, a pure term, and `flipSwap r` is `r[b̄/b]`.  `flipSwap_subst`: the term under
  a substitution.  The axiom `flip-swap` is the form with `⊕`, which every signature with a
  choice can state.
* `not_readOnly_flip`: `flip` is not read-only as (I6) reads it; see `Thread/FlipRo.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {k : sigD16.LTy}

variable (𝔸) in
/-- `flip` in the machine of threads of the standard model. -/
noncomputable abbrev flipS : (modelD16 𝔸).Mt.Sched := (modelD16 𝔸).flipS

/-- `b̄`: the other injection, for `b` the newest variable. -/
def flipNot : Tm sigD16 .pure (.sum .unit .unit :: Γ) (.sum .unit .unit) :=
  .case (.var .z) (.inr .unit) (.inl .unit)

/-- `r[b̄/b]`, for `b` the newest variable of `r`. -/
noncomputable def flipSwap (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg) :
    CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg :=
  r.subst (Subst.wk.cons flipNot)

end Std

end SSA
