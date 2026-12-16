module

import Silmaril.SSA.DesignatedRuns.Thms

/-! Direct typing with segment effects and every rule of the pinned calculus. -/

namespace SSA.Designated.Ref

open _root_.SSA.Designated.SC
open scoped ProdAlg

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

-- L1's conflicting singleton locksets fail K3's segment premise.
example {Es : EffSem I} {γ : I.env Γ} {D : Finset 𝔸} {x : I.lab l}
    {m : WithTop ℕ} {O O' : Finset ℕ} (hne : O ≠ O')
    (hL : L.at γ x = {((SepAlg.emp, Obs.obs m O') : LPart 𝔸 W T.Fml)}) :
    ¬ EffAt Es .ro L γ D (Tree.ret x) (SepAlg.emp, Obs.obs m O) := by
  intro he
  have hx := (DesignatedRuns.effAt_ro_ret_iff.mp he).2.1
  rw [hL, Set.mem_singleton_iff] at hx
  exact hne (Obs.obs.inj (congrArg Prod.snd hx)).2

include hE hI hW hL hS ha hx

-- The left typing need not originally have the read-only predicate.
-- Transfer it by an inner equation, then use it with arbitrary assertions.
example {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε₀ ε : 𝓔.E Γ}
    (h₀ : CDer Sg 𝓔 Ax (.reg .part L r P ε₀))
    (he : CDer Sg 𝓔 Ax (.eqReg false L r r' P)) (h₁ : CDer Sg 𝓔 Ax (.reg .part L r' P ε))
    (hro : 𝓔.pred .ro ε) (F' F : CAssn T Γ) (δ : 𝓔.E Γ) :
    (scRuns T).ValidReg (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) := by
  have h := CDer.roInv .part (CDer.eqEffectReg .part h₀ he h₁) hro F' F δ
  exact (DesignatedRuns.typing_std hE hI hW hL hS ha hx (by trivial) (cDer_iff_on.mp h)).1

-- Change just the effects of the entry label type.
example {t t' : CTm T Γ ξ l (.lab k)} {M₀ M : LTyR T.parts Γ k}
    (h₀ : CDer Sg 𝓔 Ax (.lab .part L t M₀)) (hm : M₀.set Fx.none = M.set Fx.none)
    (he : CDer Sg 𝓔 Ax (.eqLab false L t t' M)) (h₁ : CDer Sg 𝓔 Ax (.lab .part L t' M)) :
    (scRuns T).ValidLab L t M ∧ CEffLab (EffSem.std hE hI hW hL) L t M := by
  have h := CDer.eqEffectLab .part h₀ hm he h₁
  exact DesignatedRuns.typing_std hE hI hW hL hS ha hx (by trivial) (cDer_iff_on.mp h)

end SSA.Designated.Ref
