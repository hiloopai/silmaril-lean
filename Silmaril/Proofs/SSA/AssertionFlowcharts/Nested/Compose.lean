module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Projection

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open PureLoop.Proofs (chain rev)

theorem ssubst_id (r : RTm I Γ l p) : r.ssubst .stoup = r := by
  induction r <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

variable {u v : RTm I Γ l (.lab k)} {t : RTm I Γ k (.lab j)} {r : RTm I Γ k .reg}
    {M : LTyR I Γ k} {J : LTyR I Γ j} {P : Assn I Γ}
    (E : PureEffects e)

include E

theorem beta_lab (hu : Pure u) (ht : Pure t) (hj : One J) :
    LabEq sg e (.slet u t) (t.ssubst u) J :=
  ⟨_, .stoupBetaLab (d1 := lab E (t := .slet u t) ⟨hu, ht⟩ hj)
    (d2 := lab E (pure_sub ht hu) hj)⟩

theorem beta_reg (hu : Pure u) (hr : Pure r) :
    RegEq sg e (.slet u r) (r.ssubst u) P :=
  ⟨_, .stoupBetaReg (d1 := reg E (r := .slet u r) ⟨hu, hr⟩ P)
    (d2 := reg E (pure_sub hr hu) P)⟩

theorem sub_lab (hu : Pure u) (hv : Pure v) (ht : Pure t) (hj : One J)
    (h : LabEq sg e u v M) (dt : Der sg e (.lab .part M t J)) :
    LabEq sg e (t.ssubst u) (t.ssubst v) J :=
  lab_chain (lab_rev (beta_lab E hu ht hj))
    (lab_chain ⟨_, h.choose_spec.congSletLab (.reflLab (d1 := dt))⟩ (beta_lab E hv ht hj))

theorem sub_reg (hu : Pure u) (hv : Pure v) (hr : Pure r)
    (h : LabEq sg e u v M) (dr : Der sg e (.reg .part M r P e.one)) :
    RegEq sg e (r.ssubst u) (r.ssubst v) P :=
  chain (rev (beta_reg E hu hr))
    (chain ⟨_, h.choose_spec.congSletReg (.reflReg (d1 := dr))⟩ (beta_reg E hv hr))

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
