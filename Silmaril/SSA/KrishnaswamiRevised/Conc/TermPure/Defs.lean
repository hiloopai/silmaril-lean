module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermPure.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# The ghost choice of two regions, and pure label terms (notes/concurrent/equations.md 4.6, 4.11)

Two notions of terms that the rules `det` and `fix-unif` of `Conc/Rules.lean` are stated with.

* `CTm.choice r r'`: the region `let b = inhale (b : 1 + 1. emp); case b {ιl _. r; ιr _. r'}`.
  The refinement `r ≲ r'` of the calculus is the equation of `CTm.choice r r'` with `r'`.
  `CTm.choice_subst`, `CTm.choice_ren`, `CTm.choice_ssubst`: the three substitutions go inside.
* `CTm.Pure t`: `t` has no instruction, no ghost step, no former of threads and no `fix`.  It is
  `LTm.Pure` of `Lab/Syntax.lean` for the terms with threads.  `CTm.Pure.subst`, `CTm.Pure.ren`,
  `CTm.Pure.wk`, `CTm.Pure.ssubst`.
* `CTm.Pure.isRet`: the denotation of a pure term is a return, at each exit for a label term.
  `CTm.Pure.exists_map`: so a pure label term `h` has a map `τ` of exits with
  `h.den γ e = Tree.ret (τ e)`, and `τ` has the support of the environment.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-! ### Pure terms -/

/-- A label term or region is pure when it has no instruction, no ghost step, no former of threads
and no `fix`. -/
inductive CTm.Pure : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → Prop
  | stoup {Γ : Ctx S} {l : S.LTy} : Pure (.stoup : CTm T Γ l (.lab l))
  | fst {Γ : Ctx S} {l k k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))} : Pure t → Pure (.fst t)
  | snd {Γ : Ctx S} {l k k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))} : Pure t → Pure (.snd t)
  | pair {Γ : Ctx S} {l k k' : S.LTy} {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} :
      Pure t → Pure s → Pure (.pair t s)
  | top {Γ : Ctx S} {l : S.LTy} : Pure (.top : CTm T Γ l (.lab .top))
  | lam {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {r : CTm T (A :: Γ) l .reg} : Pure r → Pure (.lam r)
  | app {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} (v : Tm S .pure Γ A) :
      Pure t → Pure (.app t v)
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) {r : CTm T (A :: Γ) l .reg} :
      Pure r → Pure (.let_ v r)
  | letpair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      {r : CTm T (B :: A :: Γ) l .reg} : Pure r → Pure (.letpair v r)
  | case {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg} :
      Pure r₁ → Pure r₂ → Pure (.case v r₁ r₂)
  | abort {Γ : Ctx S} {l : S.LTy} (v : Tm S .pure Γ .zero) :
      Pure (.abort v : CTm T Γ l .reg)
  | slet {Γ : Ctx S} {l k : S.LTy} {P : S.CTy} {t : CTm T Γ l (.lab k)} {u : CTm T Γ k P} :
      Pure t → Pure u → Pure (.slet t u)

/-- The denotation is a return: at each exit, for a label term. -/
def CSem.IsRet {l : S.LTy} : {P : S.CTy} → CSem T l P → Prop
  | .lab _, f => ∀ e, ∃ z, f e = Tree.ret z
  | .reg, c => ∃ z, c = Tree.ret z

end Ref

end SSA
