module

public import Silmaril.SSA.CASStage.Defs
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms
import Silmaril.Proofs.SSA.CASStage.Exchange
import Silmaril.Proofs.SSA.CASStage.Funding
import Silmaril.Proofs.SSA.CASStage.Return

/-! Caller rules for Neel Krishnaswami's *ssa-v2* atomic stage. See
`docs/ssa/ssa-v2/comparisons/cas-stage.md` for the scope of the results. -/

public section
namespace SSA.CASStage

open Nom SepAlg RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel OpSpec CAssn CEffAlg CAx CTm LTyR)
open Lockset.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {N : sig.ThrDes} {T : ThrModel (interp A Fam) N} {Γ : Ctx sig}

variable {app : Fam → Val A → T.Fml}
    {ha : ∀ (π : FinPerm A) (Q : Fam) (y : Val A), app (π • Q) (π • y) = π • app Q y}

/-! ## Funding the exchange -/

/-- Allocation takes nothing. Its exchange must fund the initial value for every result name. -/
theorem alloc_exchange_iff (a : (allocAtSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .allocAt)) (e : Tm sig .pure Γ .unit)
    (F : CAssn T Γ) (B : CAssn T (trg .allocAt :: Γ)) :
    OpSpec.Exch a v e F B ↔ F.wk.Entails ((allocReserve a v).wk.star B) :=
  Proofs.alloc_exchange_iff a v e F B

/-- Unshare puts nothing. Its full withdrawal is available to the continuation. -/
theorem unshare_exchange_iff (a : (unshareSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .unshare)) (e : Tm sig .pure Γ .unit)
    (F : CAssn T Γ) (B : CAssn T (trg .unshare :: Γ)) :
    OpSpec.Exch a v e F B ↔ (F.wk.star (OpSpec.takeAt a v e)).Entails B :=
  Proofs.unshare_exchange_iff a v e F B

/-- Reserve the initial resource and retain an arbitrary frame. -/
theorem alloc_reserved (a : (allocAtSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .allocAt)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    OpSpec.Exch a v e ((allocReserve a v).star F) F.wk :=
  Proofs.alloc_reserved a v e F

/-- Recover the resource of the returned value beside any frame. -/
theorem unshare_recover (a : (unshareSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .unshare)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    OpSpec.Exch a v e F ((OpSpec.takeAt a v e).star F.wk) :=
  Proofs.unshare_recover a v e F

/-- Exchange the desired resource for the old one without changing the frame. -/
theorem xchg_reserved (a : (xchgSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .xchg)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    OpSpec.Exch a v e ((xchgReserve a v).star F) ((OpSpec.takeAt a v e).star F.wk) :=
  Proofs.xchg_reserved a v e F

/-- Fund a writing CAS by reserving the desired resource. On success recover the expected one. -/
theorem cas_reserved (a : (casSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .cas)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    Transfer a v e ((hit (OpSpec.putAt a v e)).star F) ((hit (OpSpec.takeAt a v e)).star F) :=
  Proofs.cas_reserved a v e F

/-- A protocol entailment leaves every frame unchanged, including on a writing CAS. -/
theorem cas_preserve (a : (casSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .cas)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ)
    (h : ∀ γ, T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.1) ⊆
      T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.2)) :
    Transfer a v e F F :=
  Proofs.cas_preserve a v e F h

/-- With empty frames, the same protocol entailment is also necessary. -/
theorem cas_empty_iff (a : (casSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .cas)) (e : Tm sig .pure Γ .unit) :
    Transfer a v e .emp .emp ↔ ∀ γ, T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.1) ⊆
      T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.2) :=
  Proofs.cas_empty_iff a v e

/-! ## Reasoning by CAS outcome -/

variable (a : (casSpec T app ha).AnnIn Γ) (v : Tm sig .pure Γ (src .cas))
    (e : Tm sig .pure Γ .unit) (F G : CAssn T Γ)

/-- Only the writing branch requires a resource entailment. -/
theorem exchange_iff : OpSpec.Exch a v e F (rest F G) ↔ Transfer a v e F G :=
  Proofs.exchange_iff a v e F G

/-- A success preserves the token and returns the outgoing frame. -/
theorem hit_iff (γ : (interp A Fam).env Γ) (p : LPart A (StW A Fam) T.Fml) :
    p ∈ ((OpSpec.postAt a v e).star (rest F G)).sat (γ, Sum.inr PUnit.unit) ↔
      p ∈ ((OpSpec.preAt a v e).star G).sat γ :=
  Proofs.hit_iff a v e F G γ p

/-- A mismatch keeps the incoming frame. Its family is satisfiable. -/
theorem miss_iff (γ : (interp A Fam).env Γ) (x : Val A) (p : LPart A (StW A Fam) T.Fml) :
    p ∈ ((OpSpec.postAt a v e).star (rest F G)).sat (γ, Sum.inl x) ↔
      p ∈ ((OpSpec.preAt a v e).star F).sat γ ∧ x ≠ ((interp A Fam).val v γ).2.1 ∧
        (T.sem (app (a.at γ).fam x)).Nonempty :=
  Proofs.miss_iff a v e F G γ x p

/-- The two continuation checks are necessary and sufficient for consequence. -/
theorem branches_iff (B : CAssn T (trg .cas :: Γ)) :
    ((OpSpec.postAt a v e).star (rest F G)).Entails B ↔ Branches a v e F G B :=
  Proofs.branches_iff a v e F G B

/-- Learning satisfiability on success costs no additional resources. -/
theorem learn_iff : Transfer a v e F (learn a v e G) ↔ Transfer a v e F G :=
  Proofs.learn_iff a v e F G

/-- On either branch the observed value has a satisfiable protocol. -/
theorem readback_iff (γ : (interp A Fam).env Γ) (x : Val A ⊕ PUnit.{1})
    (p : LPart A (StW A Fam) T.Fml) :
    p ∈ (readback a v e F G).sat (γ, x) ↔
      p ∈ ((OpSpec.postAt a v e).star (rest F G)).sat (γ, x) ∧
        (T.sem (app (a.at γ).fam (observed ((interp A Fam).val v γ).2.1 x))).Nonempty :=
  Proofs.readback_iff a v e F G γ x p

variable {a e F G} {ξ : Comp Γ} {l : sig.LTy} {L : LTyR T.parts Γ l}
    {B : CAssn T (trg .cas :: Γ)} {r : CTm T (trg .cas :: Γ) ξ.c l .reg}
    {x : Tm sig .pure ξ.ctx (src .cas)}

/-- Safety of the CAS node and its continuation in the actual RA stage. -/
theorem valid_cas (h : Transfer a x.lg e F G) (hb : Branches a x.lg e F G B)
    (hr : (aPart T app).ValidReg L.wk r B) :
    (aPart T app).ValidReg L (.op (.inr .cas) x r) ((OpSpec.preAt a x.lg e).star F) :=
  Specified.Ref.SafeRel.ValidReg.op (aPart_cas ha) a x e (fun _ => trivial)
    ((exchange_iff ..).2 h) (hr.conseq ((branches_iff ..).2 hb))

variable {E : CEffAlg T} {Ax : CAx T} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    {μ : Mode} {ε : E.E Γ}

/-- Derive the same rule with only operation and consequence enabled.
The operation effect is sequenced before the continuation effect. -/
theorem derive_cas (op : R false .op) (conseq : R false .conseq)
    (h : Transfer a x.lg e F G) (hb : Branches a x.lg e F G B)
    (hr : CDerOn (aSpecs T app ha) E Ax R (.reg μ L.wk r B (E.wk ε))) :
    CDerOn (aSpecs T app ha) E Ax R (.reg μ L (.op (.inr .cas) x r)
      ((OpSpec.preAt a x.lg e).star F) (E.seq (E.act (.inr .cas) x.lg) ε)) :=
  CDerOn.op (Sg := aSpecs T app ha) (f := .inr .cas) op μ a x e (fun _ => trivial) ((exchange_iff ..).2 h)
    (CDerOn.conseq conseq μ hr ((branches_iff ..).2 hb))

/-! ## Returning the operation result -/

/-- A single atomic operation followed by a jump with its result.
Construct both the derivation and RA validity without any continuation premise. -/
theorem return_op (st : R false .stoup) (br : R false .app) (op : R false .op)
    (k : Op) (a : ((aSpecs T app ha).sp (.inr k)).AnnIn Γ)
    (v : Tm sig .pure ξ.ctx (src k)) (e : Tm sig .pure Γ ((aSpecs T app ha).sp (.inr k)).G)
    {F : CAssn T Γ} {F' : CAssn T (trg k :: Γ)}
    (side : ∀ γ, ((aSpecs T app ha).sp (.inr k)).side (a.at γ))
    (hex : OpSpec.Exch a v.lg e F F') :
    let L : LTyR T.parts Γ (.arr (trg k)) :=
      .arr _ ((OpSpec.postAt a v.lg e).star F') (E.fx (E.wk (A := trg k) ε))
    let r : CTm T Γ ξ (.arr (trg k)) .reg := .op (.inr k) v (.app .stoup (.var .z))
    let P := (OpSpec.preAt a v.lg e).star F
    CDerOn (aSpecs T app ha) E Ax R (.reg μ L r P (E.seq (E.act (.inr k) v.lg) ε)) ∧
      (aPart T app).ValidReg L r P :=
  Proofs.return_op st br op k a v e side hex

/-- The allocation-only rule also records freshness at the return label. -/
theorem return_alloc (st : R false .stoup) (br : R false .app) (fresh : R false .opFresh)
    (a : (allocAtSpec T app ha).AnnIn Γ) (v : Tm sig .pure ξ.ctx (src .allocAt))
    (e : Tm sig .pure Γ .unit) {F : CAssn T Γ} {F' : CAssn T (trg .allocAt :: Γ)}
    (precise : ∀ γ u, Precise T.sem (app (a.at γ) u)) (hex : OpSpec.Exch a v.lg e F F') :
    let L : LTyR T.parts Γ (.arr (trg .allocAt)) :=
      .arr _ (((OpSpec.postAt a v.lg e).star F').and .fresh) (E.fx (E.wk (A := trg .allocAt) ε))
    let r : CTm T Γ ξ (.arr (trg .allocAt)) .reg :=
      .op (.inr .allocAt) v (.app .stoup (.var .z))
    let P := (OpSpec.preAt a v.lg e).star F
    CDerOn (aSpecs T app ha) E Ax R (.reg μ L r P (E.seq (E.act (.inr .allocAt) v.lg) ε)) ∧
      (aPart T app).ValidReg L r P :=
  Proofs.return_alloc st br fresh a v e precise hex

end SSA.CASStage
