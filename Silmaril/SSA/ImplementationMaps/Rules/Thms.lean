module

public import Silmaril.SSA.ImplementationMaps.Rules.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Rules.Logic

import Silmaril.Proofs.SSA.ImplementationMaps.Rules

/-! Simultaneous transport of the typing and equation rules of Krishnaswami's §7.1. -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {F : Syntax I}
  {E D : EffAlg I} {G : Effects F E D} {U V : Specs I}

theorem splice {m : Mode} {L : LTyR I Γ l} {c : RTm I Γ (.arr A) .reg}
    {r : RTm I (A :: Γ) l .reg} {P Z : Assn I Γ} {Q : Assn I (A :: Γ)} {a b : D.E Γ}
    (hc : Der V D (.reg .tot (.arr A Q Fx.one) c P a))
    (hr : Der V D (.reg m L.wk r (Q.star Z.wk) (D.wk b))) :
    Der V D (.reg m L (.slet (.lam r) c) (P.star Z) (D.seq a b)) :=
  Proofs.splice hc hr

theorem typed_call (H : Actions G U V) {m : Mode} {L : LTyR I Γ l} {f : S.EOp}
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G)
    {r : RTm I (S.etrg f :: Γ) l .reg} {Z : Assn I Γ} {a : D.E Γ}
    (hr : Der V D (.reg m L.wk r ((F.assn ((U.sp f).postAt v e)).star Z.wk) (D.wk a))) :
    Der V D (.reg m L (call (F.body f) (F.value v) r)
      ((F.assn ((U.sp f).preAt v e)).star Z) (D.seq (G.send (E.act f v)) a)) :=
  Proofs.typed_call H v e hr

theorem congr_call (H : Actions G U V) (K : Logic F) {L : LTyR I Γ l} {f : S.EOp}
    {v w : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ (U.sp f).G)
    {r s : RTm I (S.etrg f :: Γ) l .reg} {Z : Assn I Γ}
    (hv : I.ValEq v w)
    (hr : Der V D (.eqReg L.wk r s ((F.assn ((U.sp f).postAt v e)).star Z.wk))) :
    Der V D (.eqReg L (call (F.body f) (F.value v) r) (call (F.body f) (F.value w) s)
      ((F.assn ((U.sp f).preAt v e)).star Z)) :=
  Proofs.congr_call H K e hv hr

/-- Transport both modes and both sorts of equations in one induction. -/
theorem preserve (H : Rules G U V) {j : Judg I E} (d : Der U E j) : Der V D (G.judgement j) :=
  Proofs.preserve H d

theorem Logic.entails (K : Logic F) {P Q : Assn I Γ} (h : P.Entails Q) :
    (F.assn P).Entails (F.assn Q) := Proofs.entails K h

theorem Logic.valEq (K : Logic F) {v w : Tm S .pure Γ A} (h : I.ValEq v w) :
    I.ValEq (F.value v) (F.value w) := Proofs.valEq K h

theorem Logic.subtype (K : Logic F) {L M : LTyR I Γ l} (h : SubD L M) :
    SubD (F.label L) (F.label M) := Proofs.subtype K h

theorem Effects.fx (G : Effects F E D) (e : E.E Γ) : D.fx (G.send e) = E.fx e :=
  Proofs.fx G e

/-- H1 and H3, with the same partial or total mode. -/
theorem Rules.region (H : Rules G U V) {m L P a} {r : RTm I Γ l .reg}
    (h : Der U E (.reg m L r P a)) :
    Der V D (.reg m (F.label L) (F.term r) (F.assn P) (G.send a)) := preserve H h

theorem Rules.label (H : Rules G U V) {m L k M} {t : RTm I Γ l (.lab k)}
    (h : Der U E (.lab m L t M)) :
    Der V D (.lab m (F.label L) (F.term t) (F.label M)) := preserve H h

/-- H2 for exact equations. -/
theorem Rules.regionEq (H : Rules G U V) {L P} {r s : RTm I Γ l .reg}
    (h : Der U E (.eqReg L r s P)) :
    Der V D (.eqReg (F.label L) (F.term r) (F.term s) (F.assn P)) := preserve H h

theorem Rules.labelEq (H : Rules G U V) {L k M} {t u : RTm I Γ l (.lab k)}
    (h : Der U E (.eqLab L t u M)) :
    Der V D (.eqLab (F.label L) (F.term t) (F.term u) (F.label M)) := preserve H h

/-- A given equation after installing a stoup (possibly a havoc) transports too.
This does not eliminate that stoup or weaken the axiom obligation. -/
theorem Rules.after (H : Rules G U V) {k L P} {r s : RTm I Γ l .reg} (t : RTm I Γ k (.lab l))
    (h : Der U E (.eqReg L (r.ssubst t) (s.ssubst t) P)) :
    Der V D (.eqReg (F.label L) ((F.term r).ssubst (F.term t))
      ((F.term s).ssubst (F.term t)) (F.assn P)) := by
  simpa only [term_ssubst] using H.regionEq h

end SSA.Ref.ImplementationMaps
