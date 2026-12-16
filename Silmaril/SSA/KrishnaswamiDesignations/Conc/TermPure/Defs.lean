module

public import Silmaril.SSA.Krishnaswami9BA.Conc.TermPure.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermPure.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-! ### The choice -/

/-- The choice of two regions, `r ⊕ r'`: `let b = flip(); case b {ιl _. r; ιr _. r'}`, for `flip`
the designated action of the signature ([equations 4.11], ghost.md "The operations"). -/
noncomputable def CTm.choice {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm T Γ ξ l .reg) : CTm T Γ ξ l .reg :=
  .op I.flip.op I.flip.unit (.case I.flip.scrut r.wk.wk r'.wk.wk)

/-! ### Pure terms -/

/-- A label term or region is pure when it has no instruction, no ghost step, no former of threads
and no `fix`. -/
inductive CTm.Pure : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P → Prop
  | stoup {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} : Pure (.stoup : CTm T Γ ξ l (.lab l))
  | fst {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t : CTm T Γ ξ l (.lab (.prod k k'))} : Pure t →
      Pure (.fst t)
  | snd {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t : CTm T Γ ξ l (.lab (.prod k k'))} : Pure t →
      Pure (.snd t)
  | pair {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t : CTm T Γ ξ l (.lab k)}
      {s : CTm T Γ ξ l (.lab k')} :
      Pure t → Pure s → Pure (.pair t s)
  | top {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} : Pure (.top : CTm T Γ ξ l (.lab .top))
  | lam {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {r : CTm T (A :: Γ) ξ.c l .reg} : Pure r →
      Pure (.lam r)
  | app {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {t : CTm T Γ ξ l (.lab (.arr A))}
      (v : Tm S .pure ξ.ctx A) :
      Pure t → Pure (.app t v)
  | let_ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (v : Tm S .pure ξ.ctx A)
      {r : CTm T (A :: Γ) ξ.c l .reg} :
      Pure r → Pure (.let_ v r)
  | letpair {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx (.prod A B))
      {r : CTm T (B :: A :: Γ) ξ.c.c l .reg} : Pure r → Pure (.letpair v r)
  | case {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B))
      {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg} :
      Pure r₁ → Pure r₂ → Pure (.case v r₁ r₂)
  | abort {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (v : Tm S .pure ξ.ctx .zero) :
      Pure (.abort v : CTm T Γ ξ l .reg)
  | slet {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {P : S.CTy} {t : CTm T Γ ξ l (.lab k)}
      {u : CTm T Γ ξ k P} :
      Pure t → Pure u → Pure (.slet t u)

/-- The denotation is a return: at each exit, for a label term. -/
def CSem.IsRet {l : S.LTy} : {P : S.CTy} → CSem T l P → Prop
  | .lab _, f => ∀ e, ∃ z, f e = Tree.ret z
  | .reg, c => ∃ z, c = Tree.ret z

/-- **The label term `h` keeps the names of `M`**, the condition of the rule `fix-unif` for names
(`CDer.fixUnifN`): at each exit `e` with a part of `M` there, if `h` jumps to the exit `e'`, the
names of `e` are among those of the environment, of `e'` and of the part. -/
def CTm.KeepsNames {Γ : Ctx S} {ξ : Comp Γ} {m m' : S.LTy} (h : CTm T Γ ξ m' (.lab m))
    (M : LTyR T.parts Γ m) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab m) (e' : I.lab m'), ∀ q ∈ M.at γ e, h.den γ e = Tree.ret e' →
    supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp e' ∪ supp q.1

end Ref

end SSA.Designated
