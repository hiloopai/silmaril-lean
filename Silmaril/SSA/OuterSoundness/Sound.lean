module

public import Silmaril.SSA.OuterSoundness.Laws
public import Silmaril.SSA.DeterministicRule.Thms
import Silmaril.Proofs.SSA.OuterSoundness.Sound

/-! # T2 with inner effect transfer for Neel Krishnaswami's concurrent SSA -/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlg T} {Ax : CAx T} {Sg : Specs I}

/-- Use a pinned non-law rule with already restricted premises. -/
theorem Der.step {c : CRule} {j : CJudg T 𝓔} (hc : c ≠ .law)
    (hs : CStep Sg 𝓔 Ax (Der Sg 𝓔 Ax) c j) : Der Sg 𝓔 Ax j :=
  .rule hc hs (fun _ d => d)

/-- The restriction includes every pinned derivation that omits the law rule. -/
theorem Der.ofOn {R : CRule → Prop} (hr : ¬ R .law) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    Der Sg 𝓔 Ax j :=
  CDerOn.induction_step (motive := Der Sg 𝓔 Ax)
    (fun _ _ hc hs => .rule (fun e => hr (e ▸ hc)) hs (fun _ x => x.2)) h

/-- All four judgment forms. No law or effect-transfer hypothesis on pool equality. -/
theorem Der.sound (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
    {j : CJudg T 𝓔} (h : Der Sg 𝓔 Ax j) :
    j.Sem (fun _ => EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) :=
  Proofs.sound hE hI hW1 hW2 hL hLP hSg hAx h

open SSA.Std

/-- Standard heap instance. The effect-transfer rules may occur at any depth. -/
theorem Der.standard {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    j.Sem (fun _ => poolEq 𝔸) (effSem 𝔸) :=
  Der.sound equivariant noInvent Heap.w1 w2 localAct (locksPrecise_of_precise thr_precise)
    specs_valid teqAt_ax h

variable {b : Bool} {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}

/-- Both regions are safe and agree as pools beside each fitting environment. -/
theorem Der.reg {r r' : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (h : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).mp h.standard

/-- Label equality checks every incoming exit and its owned part. -/
theorem Der.lab {t t' : CTm (thr 𝔸) Γ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (h : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqLab b L t t' K)) :
    CEqLab (poolEq 𝔸) L t t' K :=
  h.standard

end SSA.OuterSoundness
