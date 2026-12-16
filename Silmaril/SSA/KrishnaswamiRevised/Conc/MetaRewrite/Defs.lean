module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-! ## The assertions of the rules depend on a value only through its meaning -/

section Congr

variable {Γ : Ctx S}

variable {T : ThrModel I}

theorem cellA_congrRev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    {v v' : Tm S .pure Γ (.base T.lck)} (R : FmlIn T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    cellARev q hq hq' s v R = cellARev q hq hq' s v' R :=
  Assn.ext fun γ => by simp only [cellARev, cellAt, h]

theorem lockA_congrRev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlIn T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    lockARev q hq hq' v R = lockARev q hq hq' v' R := cellA_congrRev q hq hq' false R h

theorem heldA_congrRev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlIn T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    heldARev q hq hq' v R = heldARev q hq hq' v' R := cellA_congrRev q hq hq' true R h

end Congr

variable {T : ThrModel I}

/-- **(F4) for the thread generators**: a generator at `v` is below the generator at a `w` equal
to `v` at the assertion.  `CEffAlg` has it for `⟨f(v)⟩` (`act_congr`); it is a condition here. -/
structure CEffAlgRev.ThreadCongr (𝓔 : CEffAlgRev T) : Prop where
  joinT : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.tid)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → 𝓔.le P (𝓔.joinT v) (𝓔.joinT w)
  detach : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.tid)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.detach v) (𝓔.detach w)
  acquire : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.acquire v) (𝓔.acquire w)
  acquire1 : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.acquire1 v) (𝓔.acquire1 w)
  release : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.release v) (𝓔.release w)
  destroy : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.destroy v) (𝓔.destroy w)

variable {𝓔 : CEffAlgRev T}

/-- What the theorem says of a judgement: a typing of a term is a typing of every term related
to it.  Nothing is said of an equation. -/
def CJudgRev.SimOK (Sg : Specs I) (Ax : CAx T) (R : CRuleRev → Prop) : CJudgRev T 𝓔 → Prop
  | .reg μ L r P ε => ∀ r', r.Sim r' → CDerOnRev Sg 𝓔 Ax R (.reg μ L r' P ε)
  | .lab μ L t M => ∀ t', t.Sim t' → CDerOnRev Sg 𝓔 Ax R (.lab μ L t' M)
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
