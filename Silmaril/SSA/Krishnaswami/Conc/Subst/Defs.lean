module

public import Silmaril.SSA.Krishnaswami.Conc.Ren.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Subst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Substitution in the terms with threads (notes/concurrent/proofs-laws.md, (T2); model.md 5.11)

The two facts of substitution that the equations "the same tree" use:

```
⟦r[σ]⟧_δ      =   ⟦r⟧_(⟦σ⟧_δ)                 CTm.den_subst
⟦u[θ/k]⟧_γ    =   ⟦u⟧_γ ; ⟦θ⟧_γ               CTm.den_ssubst
```

* `FmlIn.subst`: substitution in a formula in a context.  A formula is its meaning at each
  environment, so this is reindexing along `Model.substEnv`, as `Assn.substS` is.
* `CTm.subst`, `CTm.den_subst`: substitution of values for the value variables, through every
  former.  `fork[P, Q]` and `newlock[R]` have their formulas substituted, and the child of a `fork`
  is substituted as the parent is: it is under no binder of a value.
* `CTm.subst₁`, `CTm.subst₂`, `CTm.substTop`: the shapes of the rules, with their denotations.
* `CTm.ssubst`, `CTm.den_ssubst`: substitution of a label term for the stoup variable is
  composition of trees.  The child of a `fork` has a stoup of its own (syntax.md 1.2, 3.11), so
  the substitution does not enter it; in the tree, the child ends with a `stop`, and what follows
  a `stop` is not there (`Tree.stopT_bind`).
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Tree

section Stop

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X Y : Type u}

/-- Nothing follows a `stop`. -/
theorem stopT_bind (k : X → Tree (thrSigF 𝔸 Fml S).R Y) :
    Tree.bind (stopT : Tree (thrSigF 𝔸 Fml S).R X) k = stopT :=
  (Tree.bind_assoc _ _ _).trans (congrArg _ (funext fun e : PEmpty => e.elim))

end Stop

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- Substitution in a formula in a context. -/
def FmlIn.subst {Γ Δ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) : FmlIn T Δ :=
  Q.map (I.substEnv σ) (I.substEnv_smul σ)

@[simp] theorem FmlIn.subst_at {Γ Δ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (Q.subst σ).at δ = Q.at (I.substEnv σ δ) := rfl

@[simp] theorem FmlIn.subst_lv {Γ Δ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) :
    (Q.subst σ).lv = Q.lv := rfl

namespace CTm

/-! ### Substitution of values -/

/-- Substitute values for the value variables. -/
def subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → Subst Γ Δ → CTm T Δ l P
  | _, _, _, _, .stoup, _ => .stoup
  | _, _, _, _, .fst t, σ => .fst (t.subst σ)
  | _, _, _, _, .snd t, σ => .snd (t.subst σ)
  | _, _, _, _, .pair t s, σ => .pair (t.subst σ) (s.subst σ)
  | _, _, _, _, .top, _ => .top
  | _, _, _, _, .lam r, σ => .lam (r.subst σ.lift)
  | _, _, _, _, .fix s t, σ => .fix (s.subst σ) (t.subst σ)
  | _, _, _, _, .app t v, σ => .app (t.subst σ) (v.subst σ)
  | _, _, _, _, .let_ v r, σ => .let_ (v.subst σ) (r.subst σ.lift)
  | _, _, _, _, .op f v r, σ => .op f (v.subst σ) (r.subst σ.lift)
  | _, _, _, _, .letpair v r, σ => .letpair (v.subst σ) (r.subst σ.lift.lift)
  | _, _, _, _, .case v r₁ r₂, σ => .case (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | _, _, _, _, .abort v, σ => .abort (v.subst σ)
  | _, _, _, _, .slet t u, σ => .slet (t.subst σ) (u.subst σ)
  | _, _, _, _, .inhale A P r, σ => .inhale A (P.substS σ.lift) (r.subst σ.lift)
  | _, _, _, _, .exhale A P r, σ => .exhale A (P.substS σ.lift) (r.subst σ.lift)
  | _, _, _, _, .observe A P r, σ => .observe A (P.substS σ.lift) (r.subst σ.lift)
  | _, _, _, _, .new r, σ => .new (r.subst σ.lift)
  | _, _, _, _, .fork P Q c r, σ => .fork (P.subst σ) (Q.subst σ) (c.subst σ) (r.subst σ.lift)
  | _, _, _, _, .join v r, σ => .join (v.subst σ) (r.subst σ)
  | _, _, _, _, .detach v r, σ => .detach (v.subst σ) (r.subst σ)
  | _, _, _, _, .newlock R r, σ => .newlock (R.subst σ) (r.subst σ.lift)
  | _, _, _, _, .acquire v r, σ => .acquire (v.subst σ) (r.subst σ)
  | _, _, _, _, .release v r, σ => .release (v.subst σ) (r.subst σ)
  | _, _, _, _, .destroy v r, σ => .destroy (v.subst σ) (r.subst σ)

/-- `e[v/x]` -/
abbrev subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (e : CTm T (A :: Γ) l P)
    (v : Tm S .pure Γ A) : CTm T Γ l P :=
  e.subst ((Subst.id Γ).cons v)

/-- `e[v/x, w/y]` -/
abbrev subst₂ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty} (e : CTm T (B :: A :: Γ) l P)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) : CTm T Γ l P :=
  e.subst (((Subst.id Γ).cons v).cons w)

/-- `e[h/x']` where `h` mentions a new newest variable. -/
abbrev substTop {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty} (e : CTm T (A' :: Γ) l P)
    (h : Tm S .pure (A :: Γ) A') : CTm T (A :: Γ) l P :=
  e.subst (Subst.wk.cons h)

/-! ### Substitution for the stoup -/

/-- `u[θ/k]`: replace the stoup variable of `u` by the label term `θ`.  The child of a `fork` has
its own stoup and is not changed. -/
def ssubst : {Γ : Ctx S} → {l₀ l : S.LTy} → {P : S.CTy} → CTm T Γ l P →
    CTm T Γ l₀ (.lab l) → CTm T Γ l₀ P
  | _, _, _, _, .stoup, θ => θ
  | _, _, _, _, .fst t, θ => .fst (t.ssubst θ)
  | _, _, _, _, .snd t, θ => .snd (t.ssubst θ)
  | _, _, _, _, .pair t s, θ => .pair (t.ssubst θ) (s.ssubst θ)
  | _, _, _, _, .top, _ => .top
  | _, _, _, _, .lam r, θ => .lam (r.ssubst θ.wk)
  | _, _, _, _, .fix s t, θ => .fix (s.ssubst θ) t
  | _, _, _, _, .app t v, θ => .app (t.ssubst θ) v
  | _, _, _, _, .let_ v r, θ => .let_ v (r.ssubst θ.wk)
  | _, _, _, _, .op f v r, θ => .op f v (r.ssubst θ.wk)
  | _, _, _, _, .letpair v r, θ => .letpair v (r.ssubst θ.wk.wk)
  | _, _, _, _, .case v r₁ r₂, θ => .case v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | _, _, _, _, .abort v, _ => .abort v
  | _, _, _, _, .slet t u, θ => .slet (t.ssubst θ) u
  | _, _, _, _, .inhale A P r, θ => .inhale A P (r.ssubst θ.wk)
  | _, _, _, _, .exhale A P r, θ => .exhale A P (r.ssubst θ.wk)
  | _, _, _, _, .observe A P r, θ => .observe A P (r.ssubst θ.wk)
  | _, _, _, _, .new r, θ => .new (r.ssubst θ.wk)
  | _, _, _, _, .fork P Q c r, θ => .fork P Q c (r.ssubst θ.wk)
  | _, _, _, _, .join v r, θ => .join v (r.ssubst θ)
  | _, _, _, _, .detach v r, θ => .detach v (r.ssubst θ)
  | _, _, _, _, .newlock R r, θ => .newlock R (r.ssubst θ.wk)
  | _, _, _, _, .acquire v r, θ => .acquire v (r.ssubst θ)
  | _, _, _, _, .release v r, θ => .release v (r.ssubst θ)
  | _, _, _, _, .destroy v r, θ => .destroy v (r.ssubst θ)

end CTm

end Ref

end SSA
