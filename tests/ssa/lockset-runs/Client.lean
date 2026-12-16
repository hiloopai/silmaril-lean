module

import Silmaril.SSA.LocksetRuns.Thms

/-! Decision 69 and inner transfer for Neel Krishnaswami’s lifted specifications. -/

namespace SSA.Lockset.Ref

open _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open scoped ProdAlg

-- No machine or effect interpretation. Even at an unlifted operation
-- family, changing label effects preserves the safety of the left term.
example {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
    {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
    {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}
    {G : Specified.Ref.OpSpecs T} (𝒮 : Specified.Ref.Safety.Moded T G)
    {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (off : ¬ R false .roInv) (on : R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M₀ M : LTyR T.parts Γ k}
    (h₀ : CDerOn G 𝓔 Ax R (.lab μ L t M₀)) (hm : M₀.set Fx.none = M.set Fx.none)
    (he : CDerOn G 𝓔 Ax R (.eqLab false L t t' M))
    (h₁ : CDerOn G 𝓔 Ax R (.lab .part L t' M)) :
    (𝒮.rel μ).ValidLab L t M :=
  LocksetRuns.safeIn_of_no_roInv 𝒮 off (.eqEffectLab on μ h₀ hm he h₁)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : 𝓔.ActValid)
  (hx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
    Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

include hE hI hW hL hS ha hx

-- Combine inner effect equality with the partial rule. The frame and exit may read the lockset.
example {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε₀ ε : 𝓔.E Γ}
    (h₀ : CDer Sg.lift 𝓔 Ax (.reg .part L r P ε₀))
    (he : CDer Sg.lift 𝓔 Ax (.eqReg false L r r' P))
    (h₁ : CDer Sg.lift 𝓔 Ax (.reg .part L r' P ε))
    (hro : 𝓔.pred .ro ε) (F' F : CAssn T Γ) (hfree : F'.LocksetFree) (δ : 𝓔.E Γ) :
    (scRuns T).ValidReg (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) := by
  have h := CDer.roInv .part (CDer.eqEffectReg .part h₀ he h₁) hro F' F (fun _ => hfree) δ
  exact (LocksetRuns.typing_std hE hI hW hL hS ha hx (by trivial) h.toOn).1

-- Total mode has no restriction on F'.
example {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (ht : CDer Sg.lift 𝓔 Ax (.reg .tot L r P ε)) (hro : 𝓔.pred .ro ε)
    (F' F : CAssn T Γ) (δ : 𝓔.E Γ) :
    (scTot T).ValidReg (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) := by
  have h := CDer.roInv .tot ht hro F' F (fun h => nomatch h) δ
  exact (LocksetRuns.typing_std hE hI hW hL hS ha hx (by trivial) h.toOn).1

-- The exact transfer criterion ranges over guarded derivations, even if the
-- same rule set admits more derivations in the earlier calculus.
example {R : Bool → SSA.Ref.CRuleD16 → Prop} :
    SpecifiedRuns.Transfer (CDerOn Sg.lift 𝓔 Ax R) R (EffSem.std hE hI hW hL) :=
  (LocksetRuns.runs_iff hE hI hW hL hS (EffGens.std hE hI hW hL hS 𝓔 ha)).1
    (fun _ hj h => LocksetRuns.typing_std hE hI hW hL hS ha hx hj h)

end SSA.Lockset.Ref
