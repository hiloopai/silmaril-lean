module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Ctx.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- **One-hole contexts.**  `CCtx T Γ' ξ' l' Γ ξ l P`: a term of `CTm T Γ ξ l P` with one hole, for
a region
in the context `Γ'` with the stoup of type `l'`. -/
inductive CCtx (T : ThrModel I 𝒩) (Γ' : Ctx S) (ξ' : Comp Γ') (l' : S.LTy) :
    (Γ : Ctx S) → Comp Γ → S.LTy → S.CTy → Type
  /-- the hole -/
  | hole : CCtx T Γ' ξ' l' Γ' ξ' l' .reg
  | fst {Γ : Ctx S} {ξ : Comp Γ} {l m₁ m₂ : S.LTy} :
      CCtx T Γ' ξ' l' Γ ξ l (.lab (.prod m₁ m₂)) → CCtx T Γ' ξ' l' Γ ξ l (.lab m₁)
  | snd {Γ : Ctx S} {ξ : Comp Γ} {l m₁ m₂ : S.LTy} :
      CCtx T Γ' ξ' l' Γ ξ l (.lab (.prod m₁ m₂)) → CCtx T Γ' ξ' l' Γ ξ l (.lab m₂)
  | pairL {Γ : Ctx S} {ξ : Comp Γ} {l m₁ m₂ : S.LTy} :
      CCtx T Γ' ξ' l' Γ ξ l (.lab m₁) → CTm T Γ ξ l (.lab m₂) → CCtx T Γ' ξ' l' Γ ξ l
          (.lab (.prod m₁ m₂))
  | pairR {Γ : Ctx S} {ξ : Comp Γ} {l m₁ m₂ : S.LTy} :
      CTm T Γ ξ l (.lab m₁) → CCtx T Γ' ξ' l' Γ ξ l (.lab m₂) → CCtx T Γ' ξ' l' Γ ξ l
          (.lab (.prod m₁ m₂))
  /-- `λx. C` -/
  | lam {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} :
      CCtx T Γ' ξ' l' (A :: Γ) ξ.c l .reg → CCtx T Γ' ξ' l' Γ ξ l (.lab (.arr A))
  /-- `fix C (k'. t)` -/
  | fixL {Γ : Ctx S} {ξ : Comp Γ} {l k m : S.LTy} :
      CCtx T Γ' ξ' l' Γ ξ l (.lab k) → CTm T Γ ξ (.prod k m) (.lab m) → CCtx T Γ' ξ' l' Γ ξ l
          (.lab m)
  /-- `fix s (k'. C)` -/
  | fixR {Γ : Ctx S} {ξ : Comp Γ} {l k m : S.LTy} :
      CTm T Γ ξ l (.lab k) → CCtx T Γ' ξ' l' Γ ξ (.prod k m) (.lab m) → CCtx T Γ' ξ' l' Γ ξ l
          (.lab m)
  /-- `C(v)` -/
  | app {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} :
      CCtx T Γ' ξ' l' Γ ξ l (.lab (.arr A)) → Tm S .pure ξ.ctx A → CCtx T Γ' ξ' l' Γ ξ l .reg
  /-- `let x = v; C` -/
  | let_ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} :
      Tm S .pure ξ.ctx A → CCtx T Γ' ξ' l' (A :: Γ) ξ.c l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg
  /-- `let x = f(v); C` -/
  | op {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (f : S.EOp) :
      Tm S .pure ξ.ctx (S.esrc f) → CCtx T Γ' ξ' l' (S.etrg f :: Γ) ξ.c l .reg → CCtx T Γ' ξ' l' Γ ξ
          l .reg
  /-- `let (x, y) = v; C` -/
  | letpair {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure ξ.ctx (.prod A B) → CCtx T Γ' ξ' l' (B :: A :: Γ) ξ.c.c l .reg → CCtx T Γ' ξ' l' Γ
          ξ l .reg
  | caseL {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure ξ.ctx (.sum A B) → CCtx T Γ' ξ' l' (A :: Γ) ξ.c l .reg → CTm T (B :: Γ) ξ.c
          l .reg →
      CCtx T Γ' ξ' l' Γ ξ l .reg
  | caseR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure ξ.ctx (.sum A B) → CTm T (A :: Γ) ξ.c l .reg → CCtx T Γ' ξ' l' (B :: Γ) ξ.c
          l .reg →
      CCtx T Γ' ξ' l' Γ ξ l .reg
  /-- `let k' = C; u` -/
  | sletL {Γ : Ctx S} {ξ : Comp Γ} {l m : S.LTy} {P : S.CTy} :
      CCtx T Γ' ξ' l' Γ ξ l (.lab m) → CTm T Γ ξ m P → CCtx T Γ' ξ' l' Γ ξ l P
  /-- `let k' = t; C` -/
  | sletR {Γ : Ctx S} {ξ : Comp Γ} {l m : S.LTy} {P : S.CTy} :
      CTm T Γ ξ l (.lab m) → CCtx T Γ' ξ' l' Γ ξ m P → CCtx T Γ' ξ' l' Γ ξ l P
  | observe {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CCtx T Γ' ξ' l' (A :: Γ) ξ.g l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg
  /-- `let a = fork[P, Q] (k'. C); r`: the hole is in the child -/
  | forkL {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (P Q : FmlIn T Γ) :
      CCtx T Γ' ξ' l' Γ ξ (.arr .unit) .reg → CTm T (.base T.tid :: Γ) ξ.c l .reg → CCtx T Γ' ξ' l'
          Γ ξ l .reg
  /-- `let a = fork[P, Q] (k'. c); C`: the hole is in the parent -/
  | forkR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (P Q : FmlIn T Γ) :
      CTm T Γ ξ (.arr .unit) .reg → CCtx T Γ' ξ' l' (.base T.tid :: Γ) ξ.c l .reg → CCtx T Γ' ξ' l'
          Γ ξ l .reg
  | join {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} :
      Tm S .pure ξ.ctx (.base T.tid) → CCtx T Γ' ξ' l' Γ ξ l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg
  | detach {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} :
      Tm S .pure ξ.ctx (.base T.tid) → CCtx T Γ' ξ' l' Γ ξ l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg
  | newlock {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (R : FmlIn T Γ) :
      CCtx T Γ' ξ' l' (.base T.lck :: Γ) ξ.c l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg
  | acquire {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} :
      Tm S .pure ξ.ctx (.base T.lck) → CCtx T Γ' ξ' l' Γ ξ l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg
  | release {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} :
      Tm S .pure ξ.ctx (.base T.lck) → CCtx T Γ' ξ' l' Γ ξ l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg
  | destroy {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} :
      Tm S .pure ξ.ctx (.base T.lck) → CCtx T Γ' ξ' l' Γ ξ l .reg → CCtx T Γ' ξ' l' Γ ξ l .reg

namespace CCtx

variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- **Plugging**: `C[r]`. -/
def plug : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CCtx T Γ' ξ' l' Γ ξ l P → CTm T
    Γ' ξ' l' .reg →
    CTm T Γ ξ l P
  | _, _, _, _, .hole, r => r
  | _, _, _, _, .fst C, r => .fst (C.plug r)
  | _, _, _, _, .snd C, r => .snd (C.plug r)
  | _, _, _, _, .pairL C s, r => .pair (C.plug r) s
  | _, _, _, _, .pairR t C, r => .pair t (C.plug r)
  | _, _, _, _, .lam C, r => .lam (C.plug r)
  | _, _, _, _, .fixL C t, r => .fix (C.plug r) t
  | _, _, _, _, .fixR s C, r => .fix s (C.plug r)
  | _, _, _, _, .app C v, r => .app (C.plug r) v
  | _, _, _, _, .let_ v C, r => .let_ v (C.plug r)
  | _, _, _, _, .op f v C, r => .op f v (C.plug r)
  | _, _, _, _, .letpair v C, r => .letpair v (C.plug r)
  | _, _, _, _, .caseL v C r₂, r => .case v (C.plug r) r₂
  | _, _, _, _, .caseR v r₁ C, r => .case v r₁ (C.plug r)
  | _, _, _, _, .sletL C u, r => .slet (C.plug r) u
  | _, _, _, _, .sletR t C, r => .slet t (C.plug r)
  | _, _, _, _, .observe A P C, r => .observe A P (C.plug r)
  | _, _, _, _, .forkL P Q C r₂, r => .fork P Q (C.plug r) r₂
  | _, _, _, _, .forkR P Q c C, r => .fork P Q c (C.plug r)
  | _, _, _, _, .join v C, r => .join v (C.plug r)
  | _, _, _, _, .detach v C, r => .detach v (C.plug r)
  | _, _, _, _, .newlock R C, r => .newlock R (C.plug r)
  | _, _, _, _, .acquire v C, r => .acquire v (C.plug r)
  | _, _, _, _, .release v C, r => .release v (C.plug r)
  | _, _, _, _, .destroy v C, r => .destroy v (C.plug r)

end CCtx

end Ref

end SSA.Designated
