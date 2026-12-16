module

public import Silmaril.SSA.Conservativity.Defs
public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqAx.Thms

@[expose] public section

namespace SSA.Conservativity

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

/-- A real, immediate return with no assumptions on its input. -/
def done : Reg S Γ (.arr .unit) := .app .stoup .unit

/-- Inhale followed by the matching exhale, before returning. -/
noncomputable def probe (T : ThrModel I) {A : S.Ty} (Q : Assn I (A :: Γ)) :
    CTm T Γ (.arr .unit) .reg :=
  .inhale A Q (.exhale .unit Q.wk (done.emb T).wk.wk)

/-- A local ghost elimination. Its side conditions concern resource assertions
and the data dependencies of the continuation. Neither side need be real. -/
inductive Deletes : CAssn T Γ → CTm T Γ l .reg → CTm T Γ l .reg → Prop
  | observe {A : S.Ty} {Q : Assn I (A :: Γ)} {P} (e : Tm S .pure Γ A)
      {r : CTm T (A :: Γ) l .reg} {u : Reg S Γ l} :
      (∀ γ, (Q.fam γ).Functional) → P.Entails ((liftA T (Q.subst e)).star .top) →
      r.erase = some u.wk → Deletes P (.observe A Q r) (r.subst₁ e)
  | new {P} {r : CTm T Γ l .reg} {u} :
      r.erase = some u → Deletes P (.new r.wk) r
  | cancel {A : S.Ty} {Q : Assn I (A :: Γ)} {P} {r : CTm T Γ l .reg} {u} :
      Q.Avail → (∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) →
      r.erase = some u → Deletes P (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) r
  | freshCancel {A : S.Ty} {Q : Assn I (A :: .base I.loc :: Γ)}
      {P} {r : CTm T Γ l .reg} {u} :
      Q.AvailNu → (∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) →
      r.erase = some u → Deletes P (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) r

/-- A finite sequence of typed deletions. The contexts are Krishnaswami's
one-hole contexts, including beneath binders and inside loops. -/
inductive Removes (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    {Γ : Ctx S} → {l : S.LTy} → LTyR T.parts Γ l →
    CTm T Γ l .reg → CTm T Γ l .reg → CAssn T Γ → Prop
  | stay {Γ l L P ε} {r : CTm T Γ l .reg} :
      CDer Sg 𝓔 Ax (.reg .part L r P ε) → Removes Sg 𝓔 Ax L r r P
  | step {Γ l L P ε ε'} {r s : CTm T Γ l .reg} :
      Deletes P r s → CDer Sg 𝓔 Ax (.reg .part L r P ε) →
      CDer Sg 𝓔 Ax (.reg .part L s P ε') → Removes Sg 𝓔 Ax L r s P
  | trans {Γ l L P} {r s t : CTm T Γ l .reg} :
      Removes Sg 𝓔 Ax L r s P → Removes Sg 𝓔 Ax L s t P → Removes Sg 𝓔 Ax L r t P
  | context {Γ l Δ k R L P M Q} {r s : CTm T Γ l .reg} {C : CCtx T Γ l Δ k .reg} :
      CLaw.SubstClosed 𝓔 Ax → CCtxDer Sg 𝓔 Ax R L P (.reg M C Q) →
      Removes Sg 𝓔 Ax L r s P → Removes Sg 𝓔 Ax M (C.plug r) (C.plug s) Q

end SSA.Conservativity
