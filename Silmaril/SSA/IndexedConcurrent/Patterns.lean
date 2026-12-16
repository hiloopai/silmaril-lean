module

public import Silmaril.SSA.IndexedConcurrent.Semantics
public import Silmaril.SSA.IndexedKrishnaswami.Unpack

/-!
# Ordered data patterns for Neel Krishnaswami's annotated regions

The telescope and field addresses are the same as for ordinary SSA.
Only pure values occur in these patterns.
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

/-- Expose the fields and each intermediate residual product in binding order. -/
def patternEnv (I : Model 𝔸 S W) {Γ : Ctx S} : {n : Nat} → (A : Fin n → S.Ty) →
    I.env Γ → I.ty (product.fold A) → I.env (SSA.Ord.ext Γ (bindings A))
  | 0, _, γ, x => (γ, x)
  | 1, _, γ, x => (γ, x)
  | 2, _, γ, x => ((γ, x.1), x.2)
  | _ + 3, A, γ, x =>
    patternEnv I (Γ := product.fold (fun i => A i.succ) :: A 0 :: Γ)
      (fun i => A i.succ) ((γ, x.1), x.2) x.2

/-- The component selected by a field address. -/
def component (I : Model 𝔸 S W) {n : Nat} (A : Fin n → S.Ty) (i : Fin n) :
    I.ty (product.fold A) → I.ty (A i) :=
  product.pick (P := I.ty) Prod.fst Prod.snd A i

def RControl.unpack {Γ : Ctx S} {l : S.LTy} : {n : Nat} → (A : Fin n → S.Ty) →
    Expr d S .pure Γ (product.fold A) →
    RControl d I (SSA.Ord.ext Γ (bindings A)) l .reg → RControl d I Γ l .reg
  | 0, _, v, r => .let_ v r
  | 1, _, v, r => .let_ v r
  | 2, _, v, r => .letpair v r
  | _ + 3, A, v, r => .letpair v (unpack (fun i => A i.succ) (.var .z) r)

def CControl.unpack {Γ : Ctx S} {l : S.LTy} : {n : Nat} → (A : Fin n → S.Ty) →
    Expr d S .pure Γ (product.fold A) →
    CControl d T (SSA.Ord.ext Γ (bindings A)) l .reg → CControl d T Γ l .reg
  | 0, _, v, r => .let_ v r
  | 1, _, v, r => .let_ v r
  | 2, _, v, r => .letpair v r
  | _ + 3, A, v, r => .letpair v (unpack (fun i => A i.succ) (.var .z) r)

end SSA.Indexed
