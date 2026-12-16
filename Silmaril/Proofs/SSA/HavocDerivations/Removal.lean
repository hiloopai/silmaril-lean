module

public import Silmaril.SSA.HavocDerivations.Defs
import Silmaril.Proofs.SSA.HavocDerivations.Free

/-! # A second reset of one cell absorbs the first across any independent primitive -/

public section

namespace SSA.HavocDerivations.Proofs

open ContextsComparison
open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

theorem op_type
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.reg .part L (.op f v r) ((liftA T ((spec f).preAt v e)).star F) Fx.none) := by
  have o := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := F) (ε := ε) .part v e h
  exact .subEffectReg .part o (Fx.le_none _)

private theorem cell_wk {A : sig.Ty} (l : Tm sig .pure Γ (.base .loc)) :
    (ptAny (𝔸 := 𝔸) l).wk (A := A) = ptAny l.wk := by
  rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, ptAny_substS, Tm.subst_ofRen]

private theorem free_op
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.op SEOp.free l (CTm.op f v r).wk)
      (.op f v (.op SEOp.free l.wk r.wk)) (input (ptAny l) ((spec f).preAt v e) F)) := by
  have first := free_type (l := l) ((op_type h).wk_reg closed .unit)
  have t := free_type (l := l.wk) (h.wk_reg closed .unit)
  rw [← cell_wk, star_left_comm] at t
  have second := op_type (L := L) (v := v) (e := e) (F := (liftA T (ptAny l)).star F) t
  rw [star_left_comm] at second
  have a := Std.ax.commute (𝔸 := 𝔸) (L := L) (P := input (ptAny l) ((spec f).preAt v e) F)
    f SEOp.free v l e .unit r.wk (by
      rw [free_preAt, input_swap, input_eq]
      exact fun _ _ ⟨p, u, hp, _, j⟩ => ⟨p, u, hp, trivial, j⟩)
  rw [shift_wk] at a
  exact (CDer.law' (.ax a) second first).symmReg

/-- Removal of a named cell exchanges with any independent standard
primitive. The suffix retains the primitive response. -/
theorem cell_exhale (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input Q ((spec f).preAt v e) F)) := by
  have hw : (Q.wk (A := sig.etrg f)).Entails (ptAny l.wk) := by
    rw [← cell_wk]
    exact fun γ => cell γ.1
  have sub : (input Q ((spec f).preAt v e) F).Entails (input (ptAny l) ((spec f).preAt v e) F) := by
    rintro γ _ ⟨p, u, ⟨hp, ht, ho⟩, hu, j⟩
    exact ⟨p, u, ⟨cell γ hp, ht, ho⟩, hu, j⟩
  have first := cell_eq (b := b) cell ((op_type h).wk_reg closed .unit)
  have second := cell_eq (b := b) hw (h.wk_reg closed .unit)
  rw [star_left_comm] at second
  have eq := CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F) v e second
  rw [star_left_comm] at eq
  exact first.symmReg.transReg (((free_op h).eqConseq sub).transReg eq)

/-- Havoc-past for every standard primitive on a separate footprint,
including nondeterministic choice, changing writes and free. -/
theorem cell_past (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r)))
      (.op f v (CTm.havoc Q.wk r)) (input Q ((spec f).preAt v e) F)) := by
  have i := CDer.inhale (𝓔 := eff 𝔸) (L := L.wk) (A := .unit) (P := Q.wk.wk)
    (F := (liftA T ((spec f).postAt v e)).star F.wk) (ε := ε) (h.wk_reg closed .unit)
  have eq := cell_exhale (b := b) (L := L) (v := v) (e := e) (F := F) cell i
  rw [← reset] at eq
  have t := op_type (L := L) (F := F) (v := v) (e := e) i
  exact (UpTo.congruence closed (restrict_cell cell) eq.symmReg).transReg ((cancel cell t).transReg eq)

/-- Concurrent §4.11. When the suffix ignores the cell, exchange is
derivable even for free. Without this premise use cell_past. -/
theorem cell_commute_of_ignores (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε))
    (ig : D (.eqReg b L.wk r (CTm.havoc Q.wk r) (input Q.wk ((spec f).postAt v e) F.wk))) :
    D (.eqReg b L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt v e) F)) := by
  rw [input_swap] at ig
  have eq := CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F) v e ig
  rw [star_left_comm] at eq
  exact (UpTo.congruence closed (restrict_cell cell) eq).transReg (cell_past cell h)

end SSA.HavocDerivations.Proofs
