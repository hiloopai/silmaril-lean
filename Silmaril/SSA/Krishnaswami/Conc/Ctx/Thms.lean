module

public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ctx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# One-hole contexts of the calculus (notes/concurrent/model.md 5.12)

A context is a term with one hole, and the hole stands for a region.

* `CCtx T Γ' l' Γ l P`: the contexts `Γ | k : l ⊢ C[−] : P` whose hole is at `Γ' | k' : l' ⊢ − : reg`.  The hole
  is under the binders that `C` has above it, so `Γ'` is `Γ` with the variables bound on the way, and
  `l'` is the type of the stoup where the hole is: `fix`, `fork` and the stoup binding change it.
  There is one constructor for each former of `CTm` and each place of a subterm in it; `hole` is
  the context that is the hole.
* `CCtx.plug C r`: `C[r]`.  It does not rename: the variables of `r` are those in scope at the hole,
  and plugging captures them.

Why an inductive type of contexts, and not a term with a distinguished variable and a
substitution: the calculus has no variable that stands for a region.  Its variables stand for
values, and the one label variable, the stoup, stands for the exits of the term.  A region with
its free variables and its stoup is not a value and is not a label term.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **One-hole contexts.**  `CCtx T Γ' l' Γ l P`: a term of `CTm T Γ l P` with one hole, for a region
in the context `Γ'` with the stoup of type `l'`. -/
inductive CCtx (T : ThrModel I) (Γ' : Ctx S) (l' : S.LTy) : Ctx S → S.LTy → S.CTy → Type
  /-- the hole -/
  | hole : CCtx T Γ' l' Γ' l' .reg
  | fst {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CCtx T Γ' l' Γ l (.lab (.prod m₁ m₂)) → CCtx T Γ' l' Γ l (.lab m₁)
  | snd {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CCtx T Γ' l' Γ l (.lab (.prod m₁ m₂)) → CCtx T Γ' l' Γ l (.lab m₂)
  | pairL {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CCtx T Γ' l' Γ l (.lab m₁) → CTm T Γ l (.lab m₂) → CCtx T Γ' l' Γ l (.lab (.prod m₁ m₂))
  | pairR {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CTm T Γ l (.lab m₁) → CCtx T Γ' l' Γ l (.lab m₂) → CCtx T Γ' l' Γ l (.lab (.prod m₁ m₂))
  /-- `λx. C` -/
  | lam {Γ : Ctx S} {l : S.LTy} {A : S.Ty} :
      CCtx T Γ' l' (A :: Γ) l .reg → CCtx T Γ' l' Γ l (.lab (.arr A))
  /-- `fix C (k'. t)` -/
  | fixL {Γ : Ctx S} {l k m : S.LTy} :
      CCtx T Γ' l' Γ l (.lab k) → CTm T Γ (.prod k m) (.lab m) → CCtx T Γ' l' Γ l (.lab m)
  /-- `fix s (k'. C)` -/
  | fixR {Γ : Ctx S} {l k m : S.LTy} :
      CTm T Γ l (.lab k) → CCtx T Γ' l' Γ (.prod k m) (.lab m) → CCtx T Γ' l' Γ l (.lab m)
  /-- `C(v)` -/
  | app {Γ : Ctx S} {l : S.LTy} {A : S.Ty} :
      CCtx T Γ' l' Γ l (.lab (.arr A)) → Tm S .pure Γ A → CCtx T Γ' l' Γ l .reg
  /-- `let x = v; C` -/
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → CCtx T Γ' l' (A :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  /-- `let x = f(v); C` -/
  | op {Γ : Ctx S} {l : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → CCtx T Γ' l' (S.etrg f :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  /-- `let (x, y) = v; C` -/
  | letpair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → CCtx T Γ' l' (B :: A :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  | caseL {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → CCtx T Γ' l' (A :: Γ) l .reg → CTm T (B :: Γ) l .reg →
      CCtx T Γ' l' Γ l .reg
  | caseR {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → CTm T (A :: Γ) l .reg → CCtx T Γ' l' (B :: Γ) l .reg →
      CCtx T Γ' l' Γ l .reg
  /-- `let k' = C; u` -/
  | sletL {Γ : Ctx S} {l m : S.LTy} {P : S.CTy} :
      CCtx T Γ' l' Γ l (.lab m) → CTm T Γ m P → CCtx T Γ' l' Γ l P
  /-- `let k' = t; C` -/
  | sletR {Γ : Ctx S} {l m : S.LTy} {P : S.CTy} :
      CTm T Γ l (.lab m) → CCtx T Γ' l' Γ m P → CCtx T Γ' l' Γ l P
  | inhale {Γ : Ctx S} {l : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CCtx T Γ' l' (A :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  | exhale {Γ : Ctx S} {l : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CCtx T Γ' l' (A :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  | observe {Γ : Ctx S} {l : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CCtx T Γ' l' (A :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  | new {Γ : Ctx S} {l : S.LTy} : CCtx T Γ' l' (.base I.loc :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  /-- `let a = fork[P, Q] (k'. C); r`: the hole is in the child -/
  | forkL {Γ : Ctx S} {l : S.LTy} (P Q : FmlIn T Γ) :
      CCtx T Γ' l' Γ (.arr .unit) .reg → CTm T (.base T.tid :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  /-- `let a = fork[P, Q] (k'. c); C`: the hole is in the parent -/
  | forkR {Γ : Ctx S} {l : S.LTy} (P Q : FmlIn T Γ) :
      CTm T Γ (.arr .unit) .reg → CCtx T Γ' l' (.base T.tid :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  | join {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CCtx T Γ' l' Γ l .reg → CCtx T Γ' l' Γ l .reg
  | detach {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CCtx T Γ' l' Γ l .reg → CCtx T Γ' l' Γ l .reg
  | newlock {Γ : Ctx S} {l : S.LTy} (R : FmlIn T Γ) :
      CCtx T Γ' l' (.base T.lck :: Γ) l .reg → CCtx T Γ' l' Γ l .reg
  | acquire {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CCtx T Γ' l' Γ l .reg → CCtx T Γ' l' Γ l .reg
  | release {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CCtx T Γ' l' Γ l .reg → CCtx T Γ' l' Γ l .reg
  | destroy {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CCtx T Γ' l' Γ l .reg → CCtx T Γ' l' Γ l .reg

namespace CCtx

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

/-- **Plugging**: `C[r]`. -/
def plug : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CCtx T Γ' l' Γ l P → CTm T Γ' l' .reg →
    CTm T Γ l P
  | _, _, _, .hole, r => r
  | _, _, _, .fst C, r => .fst (C.plug r)
  | _, _, _, .snd C, r => .snd (C.plug r)
  | _, _, _, .pairL C s, r => .pair (C.plug r) s
  | _, _, _, .pairR t C, r => .pair t (C.plug r)
  | _, _, _, .lam C, r => .lam (C.plug r)
  | _, _, _, .fixL C t, r => .fix (C.plug r) t
  | _, _, _, .fixR s C, r => .fix s (C.plug r)
  | _, _, _, .app C v, r => .app (C.plug r) v
  | _, _, _, .let_ v C, r => .let_ v (C.plug r)
  | _, _, _, .op f v C, r => .op f v (C.plug r)
  | _, _, _, .letpair v C, r => .letpair v (C.plug r)
  | _, _, _, .caseL v C r₂, r => .case v (C.plug r) r₂
  | _, _, _, .caseR v r₁ C, r => .case v r₁ (C.plug r)
  | _, _, _, .sletL C u, r => .slet (C.plug r) u
  | _, _, _, .sletR t C, r => .slet t (C.plug r)
  | _, _, _, .inhale A P C, r => .inhale A P (C.plug r)
  | _, _, _, .exhale A P C, r => .exhale A P (C.plug r)
  | _, _, _, .observe A P C, r => .observe A P (C.plug r)
  | _, _, _, .new C, r => .new (C.plug r)
  | _, _, _, .forkL P Q C r₂, r => .fork P Q (C.plug r) r₂
  | _, _, _, .forkR P Q c C, r => .fork P Q c (C.plug r)
  | _, _, _, .join v C, r => .join v (C.plug r)
  | _, _, _, .detach v C, r => .detach v (C.plug r)
  | _, _, _, .newlock R C, r => .newlock R (C.plug r)
  | _, _, _, .acquire v C, r => .acquire v (C.plug r)
  | _, _, _, .release v C, r => .release v (C.plug r)
  | _, _, _, .destroy v C, r => .destroy v (C.plug r)

end CCtx

end Ref

end SSA
