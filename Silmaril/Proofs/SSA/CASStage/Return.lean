module

public import Silmaril.SSA.CASStage.Defs
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms

public section
namespace SSA.CASStage.Proofs

open Nom RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel OpSpec CAssn CEffAlg CAx CTm LTyR)
open Lockset.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {N : sig.ThrDes} {T : ThrModel (interp A Fam) N} {Γ : Ctx sig} {ξ : Comp Γ}
    {app : Fam → Val A → T.Fml}
    {ha : ∀ (π : FinPerm A) (Q : Fam) (y : Val A), app (π • Q) (π • y) = π • app Q y}
    {B : sig.Ty} {E : CEffAlg T} {Ax : CAx T} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    {μ : Mode} {ε : E.E Γ}

-- Weakening the exit and substituting the newest computational variable
-- recovers the original assertion, including its dependence on the reply.
private theorem jump (st : R false .stoup) (br : R false .app) (P : CAssn T (B :: Γ)) :
    let L : LTyR T.parts Γ (.arr B) := .arr B P (E.fx (E.wk (A := B) ε))
    CDerOn (aSpecs T app ha) E Ax R (.reg (ξ := ξ.c) μ L.wk (.app .stoup (.var .z)) P (E.wk ε)) := by
  intro L
  have j := CDerOn.app (Sg := aSpecs T app ha) (Ax := Ax) (𝓔 := E) (ε := E.wk ε) br μ
    (CDerOn.stoup st μ (ξ := ξ.c) (L := L.wk)) (.var .z) (Fx.le_refl _)
  convert j using 3
  exact Designated.Ref.Assn.ext fun ⟨γ, b⟩ =>
    congrArg (fun z => P.sat (γ, z)) (T.parts.val_lg_z ξ γ b).symm

private theorem safe_jump (φ : Fx) (P : CAssn T (B :: Γ)) :
    let L : LTyR T.parts Γ (.arr B) := .arr B P φ
    (aPart T app).ValidReg (ξ := ξ.c) L.wk (.app .stoup (.var .z)) P := by
  intro L
  have j := Designated.Ref.SafeRel.ValidReg.app (R := aPart T app)
    (Designated.Ref.SafeRel.ValidLab.stoup (ξ := ξ.c) aPart_ret L.wk) (.var .z)
  convert j using 1
  exact Designated.Ref.Assn.ext fun ⟨γ, b⟩ =>
    congrArg (fun z => P.sat (γ, z)) (T.parts.val_lg_z ξ γ b).symm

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
      (aPart T app).ValidReg L r P := by
  intro L r P
  exact ⟨CDerOn.op op μ a v e side hex (jump st br _),
    Specified.Ref.SafeRel.ValidReg.op (aPart_op ha (.inr k)) a v e side hex (safe_jump _ _)⟩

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
      (aPart T app).ValidReg L r P := by
  intro L r P
  exact ⟨CDerOn.opFresh (Sg := aSpecs T app ha) (f := .inr .allocAt) fresh μ a v e trivial
      precise hex (jump st br _),
    Specified.Ref.SafeRel.ValidReg.opFresh (aPart_allocAt ha) trivial a v e precise hex
      (safe_jump _ _)⟩

end SSA.CASStage.Proofs
