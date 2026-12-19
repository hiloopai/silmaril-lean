module

public import Silmaril.Proofs.SSA.SchedulerRecords.Matching
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.SSA.TypedCompleteness.Existing.Thms
import Silmaril.SSA.TypedCompleteness.Complete.Thms
import Silmaril.SSA.RuleCorrespondence.Derived
import Silmaril.SSA.HandlerChains.Thms

/-! Independent results for Neel Krishnaswami's *ssa-v2* base equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Exchange.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom SepAlg
open Silmaril.SSA.AssertionCompleteness (realize)
open TypedCompleteness.Existing BasePreservation.Escape RuleCorrespondence
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
local notation "I" => model N
local notation "H" => Der (baseSpecs N) (HeapTypicality.effects N)
variable {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r s : Reg sig (Bit :: Bit :: Γ) l}

private def slice (P : Assn I Γ) (r s : Reg sig (Bit :: Bit :: Γ) l) : Assn I Γ where
  sat γ := {w | w ∈ P.sat γ ∧ Aligned r s γ w}
  smul_mem π γ w hw := by
    refine ⟨P.smul_mem π γ w hw.1, fun a b => ?_⟩
    let δ : (model N).env (Bit :: Bit :: Γ) := ((γ, π⁻¹ • a), π⁻¹ • b)
    have shift (v : Reg sig (Bit :: Bit :: Γ) l) :
        (realize I v).den ((π • γ, a), b) = π • (realize I v).den δ := by
      have eq : π • (realize I v).den δ = (realize I v).den (π • δ) := RTm.den_smul π (realize I v) δ
      rw [eq]
      congr 1
      change ((π • γ, a), b) = ((π • γ, π • (π⁻¹ • a)), π • (π⁻¹ • b))
      rw [smul_inv_smul, smul_inv_smul]
    have hE : (model N).M.Equivariant := Machine.withGhost_equivariant equivariant
    rw [shift r, shift s, Machine.out_smul hE, Machine.out_smul hE,
      hw.2 (π⁻¹ • a) (π⁻¹ • b)]

private theorem lift {u v : RTm I (Bit :: Γ) l .reg}
    (e : Proven (.eqReg L.wk u v P.wk)) :
    Proven (.eqReg L (.op .ch .unit u) (.op .ch .unit v) P) := by
  have h := Der.congOp (Sg := specs N) (𝓔 := HeapTypicality.effects N) (f := .ch)
    (L := L) (v := .unit) (v' := .unit) (F := P) .unit (fun _ => rfl)
    (e.conseqEq (fun _ _ ⟨_, f, he, hf, j⟩ => join_func (he ▸ j) (join_comm (join_emp f)) ▸ hf))
  exact h.conseqEq (fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩)

private theorem compare (hr : existing r) (hs : existing s)
    (dr : TypReg L.wk.wk (realize I r) P.wk.wk) (ds : TypReg L.wk.wk (realize I s) P.wk.wk) :
    H (.eqReg L (queries r) (queries s) (slice P r s)) := by
  have sub : (((slice P r s).wk (A := Bit)).wk (A := Bit)).Entails P.wk.wk := fun _ _ h => h.1
  have a := ((typing_iff hr).mp dr).forgetReg.conseq sub
  have b := ((typing_iff hs).mp ds).forgetReg.conseq sub
  have z := (TypedCompleteness.Complete.bare_iff (existing_iff.mp hr).1 (existing_iff.mp hs).1 a b).mpr
    (fun ⟨⟨_, x⟩, y⟩ _ hw => hw.2 x y)
  exact HandlerChains.extend (baseSpecs N) (lift (lift z))

private theorem swapped (ds : TypReg L.wk.wk (realize I s) P.wk.wk) :
    TypReg L.wk.wk (realize I (s.ren Ren.swap)) P.wk.wk := by
  rintro ⟨⟨γ, a⟩, b⟩
  have h := ds ((γ, b), a)
  rw [exchanged, LTyR.post_wk, LTyR.post_wk]
  rw [LTyR.post_wk, LTyR.post_wk] at h
  exact h

theorem commute (hs : existing s) (ds : TypReg L.wk.wk (realize I s) P.wk.wk) :
    H (.eqReg L (queries s) (queries (s.ren Ren.swap)) P) := by
  have e := HeapRule.commute (P := P) .ch .ch .unit .unit .unit .unit (realize I s)
    (fun _ w _ => ⟨emp, w, ⟨emp, emp, rfl, rfl, join_emp emp⟩, trivial, join_comm (join_emp w)⟩)
  rw [← exchange] at e
  exact RuleCorrespondence.derive e (HandlerChains.extend (baseSpecs N) (total hs ds))
    (HandlerChains.extend (baseSpecs N) (total (existing_ren hs _) (swapped ds)))

theorem glue (hr : existing r) (hs : existing s)
    (dr : TypReg L.wk.wk (realize I r) P.wk.wk) (ds : TypReg L.wk.wk (realize I s) P.wk.wk)
    (h : ∀ γ w, w ∈ P.sat γ → Aligned r s γ w ∨ Aligned r (s.ren Ren.swap) γ w) :
    H (.eqReg L (queries r) (queries s) P) := by
  have unchanged := compare hr hs dr ds
  have crossed := compare hr (existing_ren hs _) dr (swapped ds)
  have back := (commute hs ds).symmReg.conseqEq (P' := slice P r (s.ren Ren.swap)) (fun _ _ hw => hw.1)
  exact (unchanged.orEq (crossed.transReg back)).conseqEq (fun γ w hw =>
    (h γ w hw).imp (fun a => ⟨hw, a⟩) (fun a => ⟨hw, a⟩))

theorem region (hr : existing r) (hs : existing s) (ok : Counts P r s)
    (h : EqReg L (queries r) (queries s) P) : H (.eqReg L (queries r) (queries s) P) :=
  glue hr hs (tail_typ h.1.typ) (tail_typ h.2.1.typ) (matching hr hs ok h)

variable {A : sig.Ty} {P : Assn (model N) (A :: Γ)}
  {x y : Reg sig (Bit :: Bit :: A :: Γ) l} {φ : Fx}

theorem label (hr : existing x) (hs : existing y) (ok : Counts P x y)
    (h : EqLab L (.lam (queries x)) (.lam (queries y)) (.arr A P φ)) :
    H (.eqLab L (.lam (queries x)) (.lam (queries y)) (.arr A P φ)) := by
  apply Der.congLam
  have body (t : RTm I (A :: Γ) l .reg) (d : TypLab L (.lam t) (.arr A P φ)) :
      ValidReg .part L.wk t P .none := by
    apply validReg_none_iff.mpr
    rintro ⟨γ, a⟩
    rw [LTyR.post_wk]
    exact d γ a
  exact region hr hs ok ⟨body _ (validLab_none_iff.mp h.1), body _ (validLab_none_iff.mp h.2.1),
    fun ⟨γ, a⟩ => h.2.2 γ a⟩

end SSA.SchedulerRecords.Exchange.Proofs
