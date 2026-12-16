module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.TermPure.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermPure.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The choice of two regions, and pure label terms
(notes/concurrent/equations.md 4.6, 4.11; notes/concurrent/ghost.md, "The operations")

Two notions of terms that the rules `det` and `fix-unif` of `Conc/Rules.lean` are stated with.

* `CTm.choice r r'`: the region `r ⊕ r' := let b = flip(); case b {ιl _. r; ιr _. r'}`, for `flip`
  the designated action of the signature (`Model.flip`, `Ref/Model.lean`).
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
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-! ### The choice -/

/-- The choice of two regions, `r ⊕ r'`: `let b = flip(); case b {ιl _. r; ιr _. r'}`, for `flip`
the designated action of the signature ([equations 4.11], ghost.md "The operations"). -/
def CTmD16.choice {Γ : Ctx S} {l : S.LTy} (r r' : CTmD16 T Γ l .reg) : CTmD16 T Γ l .reg :=
  .op I.flip.op I.flip.unit (.case I.flip.scrut r.wk.wk r'.wk.wk)

/-! ### Pure terms -/

/-- A label term or region is pure when it has no instruction, no ghost step, no former of threads
and no `fix`. -/
inductive CTmD16.Pure : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → Prop
  | stoup {Γ : Ctx S} {l : S.LTy} : Pure (.stoup : CTmD16 T Γ l (.lab l))
  | fst {Γ : Ctx S} {l k k' : S.LTy} {t : CTmD16 T Γ l (.lab (.prod k k'))} : Pure t → Pure (.fst t)
  | snd {Γ : Ctx S} {l k k' : S.LTy} {t : CTmD16 T Γ l (.lab (.prod k k'))} : Pure t → Pure (.snd t)
  | pair {Γ : Ctx S} {l k k' : S.LTy} {t : CTmD16 T Γ l (.lab k)} {s : CTmD16 T Γ l (.lab k')} :
      Pure t → Pure s → Pure (.pair t s)
  | top {Γ : Ctx S} {l : S.LTy} : Pure (.top : CTmD16 T Γ l (.lab .top))
  | lam {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {r : CTmD16 T (A :: Γ) l .reg} : Pure r → Pure (.lam r)
  | app {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {t : CTmD16 T Γ l (.lab (.arr A))} (v : Tm S .pure Γ A) :
      Pure t → Pure (.app t v)
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) {r : CTmD16 T (A :: Γ) l .reg} :
      Pure r → Pure (.let_ v r)
  | letpair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      {r : CTmD16 T (B :: A :: Γ) l .reg} : Pure r → Pure (.letpair v r)
  | case {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      {r₁ : CTmD16 T (A :: Γ) l .reg} {r₂ : CTmD16 T (B :: Γ) l .reg} :
      Pure r₁ → Pure r₂ → Pure (.case v r₁ r₂)
  | abort {Γ : Ctx S} {l : S.LTy} (v : Tm S .pure Γ .zero) :
      Pure (.abort v : CTmD16 T Γ l .reg)
  | slet {Γ : Ctx S} {l k : S.LTy} {P : S.CTy} {t : CTmD16 T Γ l (.lab k)} {u : CTmD16 T Γ k P} :
      Pure t → Pure u → Pure (.slet t u)

/-- The denotation is a return: at each exit, for a label term. -/
def CSemD16.IsRet {l : S.LTy} : {P : S.CTy} → CSemD16 T l P → Prop
  | .lab _, f => ∀ e, ∃ z, f e = Tree.ret z
  | .reg, c => ∃ z, c = Tree.ret z

/-- **The label term `h` keeps the names of `M`**, the condition of the rule `fix-unif` for names
(`CDer.fixUnifN`): at each exit `e` with a part of `M` there, if `h` jumps to the exit `e'`, the
names of `e` are among those of the environment, of `e'` and of the part. -/
def CTmD16.KeepsNames {Γ : Ctx S} {m m' : S.LTy} (h : CTmD16 T Γ m' (.lab m))
    (M : LTyRD16 T.parts Γ m) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab m) (e' : I.lab m'), ∀ q ∈ M.at γ e, h.den γ e = Tree.ret e' →
    supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp e' ∪ supp q.1

end Ref

end SSA
