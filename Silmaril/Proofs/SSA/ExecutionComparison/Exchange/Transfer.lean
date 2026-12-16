module

public import Silmaril.SSA.ExecutionComparison.Exchange.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Syntax
meta import Silmaril.SSA.Krishnaswami.Conc.MetaTag.Thms

public section

namespace SSA.ExecutionComparison.Exchange.Proofs

open Nom Ref PrimitiveExchange
variable {Γ Δ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {A : sig.Ty}

private theorem spin_typed (L : LTyR model Γ l) (P : Assn model Γ) (ε : effects.E Γ) :
    Der target effects (.reg .part L spin P ε) :=
  .conseq (.app (.fix (M := .arr .unit .top (effects.fx ε)) .top (.snd .stoup))
    .unit ⟨id, id, id⟩) (fun _ _ _ => Set.mem_univ _)

private theorem noChoice {B : sig.Ty} {Q : Assn I (A :: B :: Γ)} (h : NoChoice Q) :
    NoChoice (pred Q) := ⟨h.heap, h.val⟩

private theorem observes {P : Assn I (A :: Γ)} {R : Assn I Γ} {e : Tm sig .pure Γ A}
    (h : R.Entails ((P.subst e).star .top)) : (pred R).Entails (((pred P).subst e).star .top) := by
  rw [← pred_apply]
  exact h

set_option maxHeartbeats 8000000 in
theorem transfer {j : Judg I grades} (d : Der shared grades j) :
    Der target effects (judge j) := by
  induction d
  all_goals simp only [judge, labels, term, labels_meet, labels_ex, labels_lower, labels_star,
    labels_and, labels_seq, labels_set, labels_wk, labels_subst, RTm.wk, RTm.subst₁, RTm.subst₂,
    RTm.substTop, RTm.choice, RTm.havoc, term_ren, term_subst, term_ssubst, pred_and, pred_star,
    pred_or, pred_ex, pred_wk, pred_ren, pred_apply, pred_subst, pred_pairTop, pred_inlTop,
    pred_inrTop, pred_eqTop, Model.ValEq, val_eq] at *
  case par => exact spin_typed _ _ _
  case ax σ F h => exact .ax σ (pred F) h.2
  all_goals rule_by_tag SSA.Ref.Der <;> first
    | assumption
    | exact sub ‹_›
    | exact eqSet ‹_›
    | exact noChoice ‹_›
    | exact observes ‹_›

end SSA.ExecutionComparison.Exchange.Proofs
