module

public import Silmaril.SSA.CASStage.Defs
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms
import Silmaril.Proofs.SSA.CASStage.Exchange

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
    (a : (casSpec T app ha).AnnIn Γ) (v : Tm sig .pure Γ (src .cas))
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
  CDerOn.op op μ a x e (fun _ => trivial) ((exchange_iff ..).2 h)
    (CDerOn.conseq conseq μ hr ((branches_iff ..).2 hb))

end SSA.CASStage
