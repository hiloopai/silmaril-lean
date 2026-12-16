module

public import Silmaril.SSA.Krishnaswami.Conc.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ctx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **One-hole contexts.**  `CCtx T Γ' l' Γ l P`: a term of `CTm T Γ l P` with one hole, for a region
in the context `Γ'` with the stoup of type `l'`. -/
inductive CCtxD16 (T : ThrModelD16 I) (Γ' : Ctx S) (l' : S.LTy) : Ctx S → S.LTy → S.CTy → Type
  /-- the hole -/
  | hole : CCtxD16 T Γ' l' Γ' l' .reg
  | fst {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CCtxD16 T Γ' l' Γ l (.lab (.prod m₁ m₂)) → CCtxD16 T Γ' l' Γ l (.lab m₁)
  | snd {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CCtxD16 T Γ' l' Γ l (.lab (.prod m₁ m₂)) → CCtxD16 T Γ' l' Γ l (.lab m₂)
  | pairL {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CCtxD16 T Γ' l' Γ l (.lab m₁) → CTmD16 T Γ l (.lab m₂) → CCtxD16 T Γ' l' Γ l (.lab (.prod m₁ m₂))
  | pairR {Γ : Ctx S} {l m₁ m₂ : S.LTy} :
      CTmD16 T Γ l (.lab m₁) → CCtxD16 T Γ' l' Γ l (.lab m₂) → CCtxD16 T Γ' l' Γ l (.lab (.prod m₁ m₂))
  /-- `λx. C` -/
  | lam {Γ : Ctx S} {l : S.LTy} {A : S.Ty} :
      CCtxD16 T Γ' l' (A :: Γ) l .reg → CCtxD16 T Γ' l' Γ l (.lab (.arr A))
  /-- `fix C (k'. t)` -/
  | fixL {Γ : Ctx S} {l k m : S.LTy} :
      CCtxD16 T Γ' l' Γ l (.lab k) → CTmD16 T Γ (.prod k m) (.lab m) → CCtxD16 T Γ' l' Γ l (.lab m)
  /-- `fix s (k'. C)` -/
  | fixR {Γ : Ctx S} {l k m : S.LTy} :
      CTmD16 T Γ l (.lab k) → CCtxD16 T Γ' l' Γ (.prod k m) (.lab m) → CCtxD16 T Γ' l' Γ l (.lab m)
  /-- `C(v)` -/
  | app {Γ : Ctx S} {l : S.LTy} {A : S.Ty} :
      CCtxD16 T Γ' l' Γ l (.lab (.arr A)) → Tm S .pure Γ A → CCtxD16 T Γ' l' Γ l .reg
  /-- `let x = v; C` -/
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → CCtxD16 T Γ' l' (A :: Γ) l .reg → CCtxD16 T Γ' l' Γ l .reg
  /-- `let x = f(v); C` -/
  | op {Γ : Ctx S} {l : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → CCtxD16 T Γ' l' (S.etrg f :: Γ) l .reg → CCtxD16 T Γ' l' Γ l .reg
  /-- `let (x, y) = v; C` -/
  | letpair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → CCtxD16 T Γ' l' (B :: A :: Γ) l .reg → CCtxD16 T Γ' l' Γ l .reg
  | caseL {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → CCtxD16 T Γ' l' (A :: Γ) l .reg → CTmD16 T (B :: Γ) l .reg →
      CCtxD16 T Γ' l' Γ l .reg
  | caseR {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → CTmD16 T (A :: Γ) l .reg → CCtxD16 T Γ' l' (B :: Γ) l .reg →
      CCtxD16 T Γ' l' Γ l .reg
  /-- `let k' = C; u` -/
  | sletL {Γ : Ctx S} {l m : S.LTy} {P : S.CTy} :
      CCtxD16 T Γ' l' Γ l (.lab m) → CTmD16 T Γ m P → CCtxD16 T Γ' l' Γ l P
  /-- `let k' = t; C` -/
  | sletR {Γ : Ctx S} {l m : S.LTy} {P : S.CTy} :
      CTmD16 T Γ l (.lab m) → CCtxD16 T Γ' l' Γ m P → CCtxD16 T Γ' l' Γ l P
  | observe {Γ : Ctx S} {l : S.LTy} (A : S.Ty) (P : AssnD16 I (A :: Γ)) :
      CCtxD16 T Γ' l' (A :: Γ) l .reg → CCtxD16 T Γ' l' Γ l .reg
  /-- `let a = fork[P, Q] (k'. C); r`: the hole is in the child -/
  | forkL {Γ : Ctx S} {l : S.LTy} (P Q : FmlInD16 T Γ) :
      CCtxD16 T Γ' l' Γ (.arr .unit) .reg → CTmD16 T (.base T.tid :: Γ) l .reg → CCtxD16 T Γ' l' Γ l .reg
  /-- `let a = fork[P, Q] (k'. c); C`: the hole is in the parent -/
  | forkR {Γ : Ctx S} {l : S.LTy} (P Q : FmlInD16 T Γ) :
      CTmD16 T Γ (.arr .unit) .reg → CCtxD16 T Γ' l' (.base T.tid :: Γ) l .reg → CCtxD16 T Γ' l' Γ l .reg
  | join {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CCtxD16 T Γ' l' Γ l .reg → CCtxD16 T Γ' l' Γ l .reg
  | detach {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CCtxD16 T Γ' l' Γ l .reg → CCtxD16 T Γ' l' Γ l .reg
  | newlock {Γ : Ctx S} {l : S.LTy} (R : FmlInD16 T Γ) :
      CCtxD16 T Γ' l' (.base T.lck :: Γ) l .reg → CCtxD16 T Γ' l' Γ l .reg
  | acquire {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CCtxD16 T Γ' l' Γ l .reg → CCtxD16 T Γ' l' Γ l .reg
  | release {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CCtxD16 T Γ' l' Γ l .reg → CCtxD16 T Γ' l' Γ l .reg
  | destroy {Γ : Ctx S} {l : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CCtxD16 T Γ' l' Γ l .reg → CCtxD16 T Γ' l' Γ l .reg

namespace CCtxD16

variable {T : ThrModelD16 I} {Γ' : Ctx S} {l' : S.LTy}

/-- **Plugging**: `C[r]`. -/
def plug : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CCtxD16 T Γ' l' Γ l P → CTmD16 T Γ' l' .reg →
    CTmD16 T Γ l P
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
  | _, _, _, .observe A P C, r => .observe A P (C.plug r)
  | _, _, _, .forkL P Q C r₂, r => .fork P Q (C.plug r) r₂
  | _, _, _, .forkR P Q c C, r => .fork P Q c (C.plug r)
  | _, _, _, .join v C, r => .join v (C.plug r)
  | _, _, _, .detach v C, r => .detach v (C.plug r)
  | _, _, _, .newlock R C, r => .newlock R (C.plug r)
  | _, _, _, .acquire v C, r => .acquire v (C.plug r)
  | _, _, _, .release v C, r => .release v (C.plug r)
  | _, _, _, .destroy v C, r => .destroy v (C.plug r)

end CCtxD16

end Ref

end SSA
