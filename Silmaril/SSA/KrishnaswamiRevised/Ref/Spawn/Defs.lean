module

public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Spawn.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

attribute [local instance] Machine.instNominalPUnit

section Rules

variable {l : S.LTy} {L : LTyR I Γ l}

theorem ValidS.narrowRev {L' : LTyR I Γ l} {P : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P)
    (hL : L'.SubRev L) : ValidS L' s P := fun γ k hk D hD =>
  (h γ k hk D hD).conseq (Machine.spawnPost_mono fun _ q hq => hL.1 γ q.1 hq)

end Rules

/-! ### The rules -/

/-- `Γ | k : L ⊢ˢ s : P`: the rules for a region that may spawn.  The leaves are the
judgements of the note for a region whose actions are those of a thread. -/
inductive DerSRev (Sg : Specs I) (𝓔 : EffAlg I) :
    {Γ : Ctx S} → {l : S.LTy} → LTyR I Γ l → STm I Γ l → Assn I Γ → Prop
  | lift {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
      {P : Assn I Γ} {ε : 𝓔.E Γ} :
      DerRev Sg 𝓔 (.reg m L r P ε) → r.Thr → DerSRev Sg 𝓔 L (.lift r) P
  | spawn {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P F : Assn I Γ} {φ : Fx}
      {e : STm I Γ (.arr .unit)} {s : STm I Γ l} :
      DerSRev Sg 𝓔 (.arr .unit .emp φ) e P → DerSRev Sg 𝓔 L s F → DerSRev Sg 𝓔 L (.spawn e s) (P.star F)
  | seq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {Q : Assn I (A :: Γ)}
      {P : Assn I Γ} {φ : Fx} {s₁ : STm I Γ (.arr A)} {s₂ : STm I (A :: Γ) l} :
      DerSRev Sg 𝓔 (.arr A Q φ) s₁ P → DerSRev Sg 𝓔 L.wk s₂ Q → DerSRev Sg 𝓔 L (.seq s₁ s₂) P
  | par {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)}
      {Q₂ : Assn I (B :: Γ)} {P₁ P₂ F : Assn I Γ} {s₁ : STm I Γ (.arr A)}
      {s₂ : STm I Γ (.arr B)} {s : STm I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} :
      DerSRev Sg 𝓔 (.arr A Q₁ φ₁) s₁ P₁ → DerSRev Sg 𝓔 (.arr B Q₂ φ₂) s₂ P₂ →
      DerSRev Sg 𝓔 L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) →
      DerSRev Sg 𝓔 L (.par s₁ s₂ s) ((P₁.star P₂).star F)
  | case {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ}
      {v : Tm S .pure Γ (.sum A B)} {s₁ : STm I (A :: Γ) l} {s₂ : STm I (B :: Γ) l} :
      DerSRev Sg 𝓔 L.wk s₁ (P.wk.and (Assn.inlTop v)) →
      DerSRev Sg 𝓔 L.wk s₂ (P.wk.and (Assn.inrTop v)) → DerSRev Sg 𝓔 L (.case v s₁ s₂) P
  | iter {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {J : Assn I (A :: Γ)} {φ : Fx}
      {v : Tm S .pure Γ A} {s : STm I (A :: Γ) (.prod l (.arr A))} :
      DerSRev Sg 𝓔 (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J →
      DerSRev Sg 𝓔 L (.iter v s) (J.subst v)
  | conseq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {s : STm I Γ l} :
      DerSRev Sg 𝓔 L s P → P'.Entails P → DerSRev Sg 𝓔 L s P'
  | narrow {Γ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {P : Assn I Γ} {s : STm I Γ l} :
      DerSRev Sg 𝓔 L s P → SubDRev L' L → DerSRev Sg 𝓔 L' s P
  | frame {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {s : STm I Γ l} :
      DerSRev Sg 𝓔 L s P → (F : Assn I Γ) → DerSRev Sg 𝓔 (L.star F) s (P.star F)
  | or {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {s : STm I Γ l} :
      DerSRev Sg 𝓔 L s P → DerSRev Sg 𝓔 L s P' → DerSRev Sg 𝓔 L s (P.or P')
  | bot {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} : DerSRev Sg 𝓔 L s .bot

end Ref

end SSA
