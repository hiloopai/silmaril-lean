module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Spawn.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Ref.Spawn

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

/-- Soundness: a derivable judgement for a region that may spawn is valid. -/
theorem DerSRev.sound {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ}
    (h : DerSRev Sg 𝓔 L s P) : ValidS L s P :=
  DerSRev.proof_sound hE hI hW1 hW2 hSg hAx h

/-- A closed program that is derivable has its triple: it does not fault, and its exits,
when all its threads have ended, are in the postcondition. -/
theorem DerSRev.close_triple {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ}
    (h : DerSRev Sg 𝓔 L s P) (γ : I.env Γ) :
    I.M.Triple (Machine.Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  (h.sound hE hI hW1 hW2 hSg hAx).close hE γ

/-- `ro-inv` for a region that is joined: it is the rule of the note, under `lift`, with nothing
done after the exits (`L ≤ L · 1`). -/
theorem DerSRev.roInv {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {l : S.LTy} {L : LTyR I Γ l}
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ} (d : DerRev Sg 𝓔 (.reg m L r P ε))
    (hro : 𝓔.pred .ro ε) (hr : r.Thr) (F' F : Assn I Γ) :
    DerSRev Sg 𝓔 ((L.and F').star F) (.lift r) ((P.and F').star F) :=
  .narrow (.lift (.roInv d hro F' F 𝓔.one) hr) (SubDRev.seq _ _)

end Ref

end SSA
