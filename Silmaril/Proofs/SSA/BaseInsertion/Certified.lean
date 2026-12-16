module

public import Silmaril.SSA.BaseInsertion.Defs
import Silmaril.SSA.RuleCorrespondence.Control

/-!
# S4 with certified replacements

This proof for Neel Krishnaswami's standard contracts adapts the elimination
of derived equations from `SSA.BaseStructure.Standard`. Use its substitution
theorem to certify each instance. Only the insertion needs this translation.
-/

public section

namespace SSA.BaseInsertion.Proofs

open Nom Ref SepAlg SSA.Std BaseStructure BaseStructure.Standard

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
  {j : Judg (model N) (HeapTypicality.effects N)}

/-- A temporary schema of region equations closed under every value substitution. -/
private def instances (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { Std.specs N with
    ax := fun L r t P => ∀ {Δ : Ctx sig} (σ : Subst _ Δ),
      Der (Std.specs N) (HeapTypicality.effects N)
        (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) (P.substS σ)) }

private theorem eliminate (h : Der (instances N) (HeapTypicality.effects N) j) :
    Der (Std.specs N) (HeapTypicality.effects N) j := by
  induction h with
  | ax σ F he => exact .frameEq (he σ) F
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem include_der (h : Der (Std.specs N) (HeapTypicality.effects N) j) :
    Der (instances N) (HeapTypicality.effects N) j := by
  induction h with
  | ax _ _ he => exact he.elim
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem include_scoped (h : Scoped (Std.specs N) (HeapTypicality.effects N) True j) :
    Scoped (instances N) (HeapTypicality.effects N) True j := by
  induction h <;> rule_by_tag SSA.BaseStructure.Scoped <;> first | assumption | apply include_der; assumption

private theorem ordinary {c : Rule} (hn : NoReplace c)
    (h : Step (Std.specs N) (HeapTypicality.effects N)
      (On (instances N) (HeapTypicality.effects N) NoReplace) c j) :
    On (instances N) (HeapTypicality.effects N) NoReplace j := by
  cases h with
  | ax _ _ he => exact he.elim
  | _ => rule_by_tag SSA.BaseStructure.On <;> assumption

private theorem use_instance {l : sig.LTy} {L : LTyR (model N) Γ l}
    {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ}
    (h : WithProducers (.eqReg L r s P)) :
    On (instances N) (HeapTypicality.effects N) NoReplace (.eqReg L r s P) := by
  have all : (instances N).ax L r s P := fun σ => producer_subst h σ
  have e := On.ax (Sg := instances N) (𝓔 := HeapTypicality.effects N) (rules := NoReplace)
    (by unfold NoReplace; decide) (Subst.id Γ) .emp (@all)
  simpa only [LTyR.substS_id, Assn.substS_id, RuleCorrespondence.subst_identity, Std.star_emp, LTyR.star_emp] using e

private theorem encode (h : WithProducers j) :
    On (instances N) (HeapTypicality.effects N) NoReplace j := by
  induction h with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | replace r hb hp hq hl hr => exact use_instance (.replace r hb hp hq hl hr)

variable {m n : Mode} {l k z : sig.LTy} {L : LTyR (model N) Γ l}
  {M : LTyR (model N) Γ k} {K : LTyR (model N) Γ z}
  {t t' : RTm (model N) Γ l (.lab k)} {r r' : RTm (model N) Γ k .reg}
  {u u' : RTm (model N) Γ k (.lab z)} {P : Assn (model N) Γ} {ε ε' : Fx}

theorem certified_reg (hr : Scoped (Std.specs N) (HeapTypicality.effects N) True (.reg m M r P ε))
    (hm : Mode.Below n m) (ht : WithProducers (.lab n L t M)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.reg n L (r.ssubst t) P ε) :=
  eliminate (BaseStructure.ssubst_reg (heapSubst N) (heap_frame N) (heap_then N) (heap_represents N)
    (include_scoped hr) hm (encode ht))

theorem certified_lab (hu : Scoped (Std.specs N) (HeapTypicality.effects N) True (.lab m M u K))
    (hm : Mode.Below n m) (ht : WithProducers (.lab n L t M)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.lab n L (u.ssubst t) K) :=
  eliminate (BaseStructure.ssubst_lab (heapSubst N) (heap_frame N) (heap_then N) (heap_represents N)
    (include_scoped hu) hm (encode ht))

theorem certified_eqReg
    (ht : WithProducers (.lab .part L t M)) (ht' : WithProducers (.lab .part L t' M))
    (hr : Scoped (Std.specs N) (HeapTypicality.effects N) True (.reg .part M r P ε))
    (hr' : Scoped (Std.specs N) (HeapTypicality.effects N) True (.reg .part M r' P ε'))
    (et : Der (Std.specs N) (HeapTypicality.effects N) (.eqLab L t t' M))
    (er : Der (Std.specs N) (HeapTypicality.effects N) (.eqReg M r r' P)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.eqReg L (r.ssubst t) (r'.ssubst t') P) :=
  eliminate (BaseStructure.ssubst_eqReg (heapSubst N) (heap_frame N) (heap_then N) (heap_represents N)
    (encode ht) (encode ht') (include_scoped hr) (include_scoped hr') (include_der et) (include_der er))

theorem certified_eqLab
    (ht : WithProducers (.lab .part L t M)) (ht' : WithProducers (.lab .part L t' M))
    (hu : Scoped (Std.specs N) (HeapTypicality.effects N) True (.lab .part M u K))
    (hu' : Scoped (Std.specs N) (HeapTypicality.effects N) True (.lab .part M u' K))
    (et : Der (Std.specs N) (HeapTypicality.effects N) (.eqLab L t t' M))
    (eu : Der (Std.specs N) (HeapTypicality.effects N) (.eqLab M u u' K)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.eqLab L (u.ssubst t) (u'.ssubst t') K) :=
  eliminate (BaseStructure.ssubst_eqLab (heapSubst N) (heap_frame N) (heap_then N) (heap_represents N)
    (encode ht) (encode ht') (include_scoped hu) (include_scoped hu') (include_der et) (include_der eu))

end SSA.BaseInsertion.Proofs
