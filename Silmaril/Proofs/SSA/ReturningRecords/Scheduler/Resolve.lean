module

public import Silmaril.SSA.ReturningRecords.Scheduler.Defs
import Silmaril.SSA.BasePreservation.ChangeExits.Thms

/-! Adapt `BaseStructure.Weakening.redirect_der` to the scheduler.
The exchange with a generated name contracts to the same term on both sides. -/

public section
namespace SSA.ReturningRecords.Scheduler.Proofs
open Ref SSA.Std BaseStructure BasePreservation.ChangeExits HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A : sig.Ty} {l k : sig.LTy} {p : sig.CTy} (b : Bool)
local notation "I" => model N
local notation "D" => Der (specs N) (effects N)

private theorem call_subst (f : sig.EOp) (v) (r : RTm I (sig.etrg f :: Γ) l .reg) (σ : Subst Γ Δ) :
    (resolveCall b f v r).subst σ = resolveCall b f (v.subst σ) (r.subst σ.lift) := by
  cases f <;> cases b <;> rfl

theorem resolve_subst (r : RTm I Γ l p) (σ : Subst Γ Δ) :
    resolve b (r.subst σ) = (resolve b r).subst σ := by
  induction r generalizing Δ <;> simp_all only [resolve, RTm.subst, call_subst]

theorem resolve_ren (r : RTm I Γ l p) (ρ : Ren Γ Δ) :
    resolve b (r.ren ρ) = (resolve b r).ren ρ := by
  rw [← subst_ofRen, resolve_subst, subst_ofRen]

theorem resolve_wk (r : RTm I Γ l p) : resolve b (r.wk (A := A)) = (resolve b r).wk :=
  resolve_ren b r Ren.wk

private theorem call_ssubst (f : sig.EOp) (v) (r : RTm I (sig.etrg f :: Γ) l .reg)
    (t : RTm I Γ k (.lab l)) :
    (resolveCall b f v r).ssubst t = resolveCall b f v (r.ssubst t.wk) := by
  cases f <;> rfl

theorem resolve_ssubst (r : RTm I Γ l p) (t : RTm I Γ k (.lab l)) :
    resolve b (r.ssubst t) = (resolve b r).ssubst (resolve b t) := by
  induction r generalizing k <;> simp_all only [resolve, RTm.ssubst, call_ssubst, resolve_wk]

private theorem exchange (r : RTm I (Bit :: .base .loc :: Γ) l .reg) :
    (RTm.new (r.ren Ren.swap)).subst₁ (bit b) = .new (r.subst₁ (bit b)) := by
  simp only [RTm.subst₁, RTm.subst, ← subst_ofRen, subst_subst]
  congr 2
  funext X x
  simp only [Subst.comp, Subst.ofRen, Tm.subst, Tm.up_pure]
  cases x with
  | z => cases b <;> rfl
  | s x => cases x <;> rfl

private theorem commute {r : RTm I (Bit :: .base .loc :: Γ) l .reg} {L : LTyR I Γ l} {P ε δ}
    (a : D (.reg .part L (.new (.let_ (bit b) r)) P ε))
    (d : D (.reg .part L (.let_ (bit b) (.new (r.ren Ren.swap))) P δ)) :
    D (.eqReg L (.new (.let_ (bit b) r)) (.let_ (bit b) (.new (r.ren Ren.swap))) P) := by
  have x := (Edit.apply (.new (.contract (.value (.let_ _ _) (by trivial)))) a).2
  have y := (Edit.apply (.contract (.value (.let_ _ _) (by trivial))) d).2
  rw [exchange] at y
  exact x.transReg y.symmReg

private theorem choice_input (v e : Tm sig .pure Γ .unit) (F : Assn I Γ) :
    (((((specs N).sp .ch).preAt v e).star F).wk.and (.eqTop (bit b))).Entails
      ((((specs N).sp .ch).postAt v e).star F.wk) :=
  fun _ _ hw => hw.1

private theorem map_op {f : sig.EOp} {m} {L : LTyR I Γ l} {F : Assn I Γ} {ε : Fx}
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs N).sp f).G)
    {r : RTm I (sig.etrg f :: Γ) l .reg}
    (h : D (.reg m L.wk r ((((specs N).sp f).postAt v e).star F.wk) ε)) :
    D (.reg m L (resolveCall b f v r) ((((specs N).sp f).preAt v e).star F) ((actFx f).both ε)) := by
  cases f with
  | ch =>
    have d := Der.let_ (v := bit b) (𝓔 := effects N) (ε := ε) (h.conseq (choice_input b v e F))
    exact d.subEffectReg (Fx.both_le_right _ _)
  | _ => exact Der.op (𝓔 := effects N) (ε := ε) v e h

private theorem map_cong {f : sig.EOp} {L : LTyR I Γ l} {F : Assn I Γ}
    {v v' : Tm sig .pure Γ (sig.esrc f)} (e : Tm sig .pure Γ ((specs N).sp f).G)
    {r s : RTm I (sig.etrg f :: Γ) l .reg} (hv : (model N).ValEq v v')
    (h : D (.eqReg L.wk r s ((((specs N).sp f).postAt v e).star F.wk))) :
    D (.eqReg L (resolveCall b f v r) (resolveCall b f v' s) ((((specs N).sp f).preAt v e).star F)) := by
  cases f with
  | ch => exact .congLet (fun _ => rfl) (h.conseqEq (choice_input b v e F))
  | _ => exact .congOp e hv h

private theorem map_comm {f : sig.EOp} {L : LTyR I Γ l} {P ε δ}
    {r : RTm I (sig.etrg f :: .base .loc :: Γ) l .reg} {v : Tm sig .pure Γ (sig.esrc f)}
    (a : D (.reg .part L (.new (resolveCall b f v.wk r)) P ε))
    (d : D (.reg .part L (resolveCall b f v (.new (r.ren Ren.swap))) P δ)) :
    D (.eqReg L (.new (resolveCall b f v.wk r)) (resolveCall b f v (.new (r.ren Ren.swap))) P) := by
  cases f with
  | ch => exact commute b a d
  | _ => exact .newCommOp a d

set_option maxHeartbeats 3600000 in
/-- Resolve every explicit sequential scheduler call to the same bit,
in a proof using any of the original rules and contracts. -/
theorem preserve {j : Judg I (effects N)} (h : D j) : D (resolveJudg b j) := by
  induction h with
  | ax _ _ h => exact h.elim
  | par h₁ h₂ ht hu _ _ _ ih => exact .par h₁ h₂ ht hu ih
  | op v e _ ih => exact map_op b v e ih
  | @opFresh m Γ l L f v e F r ε hf _ ih =>
    change f = .alloc at hf
    subst f
    exact .opFresh (ε := ε) v e rfl ih
  | congOp e hv _ ih => exact map_cong b e hv ih
  | newCommOp _ _ a d =>
    simp only [resolveJudg, resolve, resolve_ren] at a d ⊢
    exact map_comm b a d
  | _ =>
    simp only [resolveJudg, RTm.havoc, RTm.choice, RTm.subst₁, RTm.subst₂, RTm.substTop,
      resolve_ssubst, resolve_subst, resolve_ren, resolve] at *
    rule_by_tag SSA.Ref.Der <;> assumption

end SSA.ReturningRecords.Scheduler.Proofs
