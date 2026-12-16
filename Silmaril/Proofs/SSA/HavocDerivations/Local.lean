module

public import Silmaril.SSA.HavocDerivations.Cover.Thms
public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.SSA.ThreadLaws.Commute.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Free
import Silmaril.Proofs.SSA.HavocDerivations.Removal
import Silmaril.Proofs.SSA.HavocDerivations.Response

/-! # Eliminating the two cuts in the pinned commute-local derivation -/

public section

namespace SSA.HavocDerivations.Proofs

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

private noncomputable abbrev take (Q : Assn (model 𝔸) Γ) : CTm T Γ (.arr .unit) .reg :=
  .exhale .unit Q.wk (response .unit)

private noncomputable abbrev call (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) :
    CTm T Γ (.arr (sig.etrg f)) .reg :=
  .op f v (response (sig.etrg f))

private theorem take_wk {A : sig.Ty} : (take Q).wk (A := A) = take Q.wk := by
  change CTm.exhale .unit (Q.wk.ren Ren.wk.lift) _ = _
  rw [lift_pred]
  rfl

private theorem take_total (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    D (.reg .tot (.arr .unit F.wk Fx.none) (take Q) ((liftA T Q).star F) Fx.none) := by
  have t := jump (L := .arr .unit F.wk Fx.none) (.stoup .tot)
  have a := CDer.exhale (𝓔 := eff 𝔸) (L := .arr .unit F.wk Fx.none) (F := F)
    (ε := Fx.none) .tot .unit hd (.conseq .tot t fun _ _ h => h.1)
  exact .subEffectReg .tot a (Fx.le_none _)

private theorem call_total :
    D (.reg .tot (.arr _ ((liftA T ((spec f).postAt v e)).star F.wk) Fx.none)
      (call f v) ((liftA T ((spec f).preAt v e)).star F) Fx.none) := by
  let K := LTyR.arr (sig.etrg f) ((liftA T ((spec f).postAt v e)).star F.wk) Fx.none
  have t := jump (L := K) (.stoup .tot)
  have a := CDer.op (𝓔 := eff 𝔸) (L := K) (F := F) (ε := Fx.none) .tot v e t
  exact .subEffectReg .tot a (Fx.le_none _)

private theorem resume {A : sig.Ty} {s : CTm T (A :: Γ) k .reg} {U : CAssn T (A :: Γ)}
    (h : D (.reg .part L.wk s U ε)) :
    D (.eqReg true L.wk (.app (CTm.lam s).wk (.var .z)) s U) := by
  have j := jump (L := L) (.lam .part (.subEffectReg .part h (Fx.le_none _)))
  have a := CDer.arrBeta (b := true) j ((eta s).symm ▸ h)
  rwa [eta] at a

private theorem cut_call
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg true L (.slet (.lam r) (call f v)) (.op f v r)
      ((liftA T ((spec f).preAt v e)).star F)) := by
  have t := CDer.lam (𝓔 := eff 𝔸) (L := L) .part (.subEffectReg .part h (Fx.le_none _))
  have a := CDer.sletReg .part t (.forgetReg (call_total (v := v) (e := e) (F := F)))
  have j := op_type (L := L) (v := v) (e := e) (F := F) (jump t)
  have m := CDer.congOp (Sg := specs 𝔸) (L := L) (F := F) v e (resume h)
  exact (CDer.stoupBetaReg a j).transReg m

private theorem cut_take {s : CTm T Γ k .reg}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (.slet (.lam s.wk) (take Q)) (.exhale .unit Q.wk s.wk)
      ((liftA T Q).star F)) := by
  have w := h.wk_reg closed .unit
  have t := CDer.lam (𝓔 := eff 𝔸) (L := L) .part (.subEffectReg .part w (Fx.le_none _))
  have a := CDer.sletReg .part t (.forgetReg (take_total (F := F) hd))
  have j := exhale_type (L := L) (F := F) hd (jump t)
  have m := CDer.congExhale (L := L) (F := F) .unit hd ((resume w).eqConseq fun _ _ z => z.1)
  exact (CDer.stoupBetaReg a j).transReg m

/-- Use the pinned commute-local derivation on two total local prefixes.
The fork transfers the formula for Q and the join returns emp. -/
theorem formula_exhale (φ : FmlIn (thr 𝔸) Γ) (rep : φ.assn = liftA T Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg true L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input Q ((spec f).preAt v e) F)) := by
  have hd := formula_determinate rep
  let E := (BodyIn.emp (𝔸 := 𝔸) (Γ := Γ)).fml 0
  have he : E.assn = .emp := fml_emp_assn 0
  have child : D (.reg .tot (.arr .unit E.wk.assn Fx.none) (take Q) φ.assn Fx.none) := by
    rw [rep, Std.assn_wk E, he, ← star_emp (liftA T Q)]
    exact take_total hd
  have parent := call_total (v := v) (e := e) (F := F)
  have hr : D (.reg .part L.wk r (E.wk.assn.star ((liftA T ((spec f).postAt v e)).star F.wk)) ε) := by
    rwa [Std.assn_wk E, he, wk_emp, emp_star]
  have m := Silmaril.SSA.ThreadLaws.Commute.derive (P := φ) (Q := E) (L := L) closed
    (fun γ => thr_precise (φ.at γ)) child parent hr trivial trivial
  rw [rep] at m
  -- The first order runs removal, then the action, then the suffix.
  have lam := CDer.lam (𝓔 := eff 𝔸) (L := L) .part (.subEffectReg .part h (Fx.le_none _))
  have a := cut_take hd (CDer.sletReg .part lam (.forgetReg parent))
  have fwd := (cut_call h).wk_eqReg closed .unit
  have c := CDer.congExhale (L := L) (F := (liftA T ((spec f).preAt v e)).star F)
    .unit hd (fwd.eqConseq fun _ _ z => z.1)
  -- In the other order, the response remains bound across removal.
  have hw : ∀ γ, (((Q.wk (A := sig.etrg f)).wk (A := .unit)).fam γ).Determinate := fun γ => hd γ.1
  have lt := CDer.lam (𝓔 := eff 𝔸) (L := L.wk) .part
    (.subEffectReg .part (h.wk_reg closed .unit) (Fx.le_none _))
  have ht := CDer.sletReg .part lt (.forgetReg (take_total hw))
  have back := cut_take hw h
  rw [star_left_comm, ← take_wk] at ht back
  have d := cut_call (L := L) (v := v) (e := e) (F := (liftA T Q).star F) ht
  have g := CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F) v e back
  rw [star_left_comm] at d g
  exact (a.transReg c).symmReg.transReg (m.transReg (d.transReg g))

end SSA.HavocDerivations.Proofs
