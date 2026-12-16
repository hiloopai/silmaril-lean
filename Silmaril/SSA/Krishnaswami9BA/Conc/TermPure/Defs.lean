module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.TermPure.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaTerm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermPure.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-! ### The choice -/

/-- The choice of two regions, `r ⊕ r'`: `let b = flip(); case b {ιl _. r; ιr _. r'}`, for `flip`
the designated action of the signature ([equations 4.11], ghost.md "The operations"). -/
def CTm9BA.choice {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm9BA T Γ ξ l .reg) : CTm9BA T Γ ξ l .reg :=
  .op I.flip.op I.flip.unit (.case I.flip.scrut r.wk.wk r'.wk.wk)

/-! ### Pure terms -/

/-- A label term or region is pure when it has no instruction, no ghost step, no former of threads
and no `fix`. -/
inductive CTm9BA.Pure : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm9BA T Γ ξ l P → Prop
  | stoup {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} : Pure (.stoup : CTm9BA T Γ ξ l (.lab l))
  | fst {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} : Pure t →
      Pure (.fst t)
  | snd {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} : Pure t →
      Pure (.snd t)
  | pair {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t : CTm9BA T Γ ξ l (.lab k)}
      {s : CTm9BA T Γ ξ l (.lab k')} :
      Pure t → Pure s → Pure (.pair t s)
  | top {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} : Pure (.top : CTm9BA T Γ ξ l (.lab .top))
  | lam {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {r : CTm9BA T (A :: Γ) ξ.c l .reg} : Pure r →
      Pure (.lam r)
  | app {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {t : CTm9BA T Γ ξ l (.lab (.arr A))}
      (v : Tm S .pure ξ.ctx A) :
      Pure t → Pure (.app t v)
  | let_ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (v : Tm S .pure ξ.ctx A)
      {r : CTm9BA T (A :: Γ) ξ.c l .reg} :
      Pure r → Pure (.let_ v r)
  | letpair {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx (.prod A B))
      {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg} : Pure r → Pure (.letpair v r)
  | case {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B))
      {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg} :
      Pure r₁ → Pure r₂ → Pure (.case v r₁ r₂)
  | abort {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (v : Tm S .pure ξ.ctx .zero) :
      Pure (.abort v : CTm9BA T Γ ξ l .reg)
  | slet {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {P : S.CTy} {t : CTm9BA T Γ ξ l (.lab k)}
      {u : CTm9BA T Γ ξ k P} :
      Pure t → Pure u → Pure (.slet t u)

/-- **The label term `h` keeps the names of `M`**, the condition of the rule `fix-unif` for names
(`CDer.fixUnifN`): at each exit `e` with a part of `M` there, if `h` jumps to the exit `e'`, the
names of `e` are among those of the environment, of `e'` and of the part. -/
def CTm9BA.KeepsNames {Γ : Ctx S} {ξ : Comp Γ} {m m' : S.LTy} (h : CTm9BA T Γ ξ m' (.lab m))
    (M : LTyRD16 T.parts Γ m) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab m) (e' : I.lab m'), ∀ q ∈ M.at γ e, h.den γ e = Tree.ret e' →
    supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp e' ∪ supp q.1

end Ref

end SSA
