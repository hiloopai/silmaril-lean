module

public import Silmaril.Proofs.SSA.BasePreservation.Generation.Caller

/-! An escaping producer whose original spelling cannot be retyped at
the enlarged exit. A base parallel caller uses the additional parameter. -/

public section
noncomputable section

namespace SSA.BasePreservation.Generation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}

private theorem pick : Generate (ghostProducer N []) (.new (temporary N [])) := .pick (.same _)

theorem certificate : Producer (returnedName N []) (.new (temporary N [])) .emp :=
  producer pick trivial (mono (ghost_closed N) (fun _ h => h.1))

private theorem compare : Live.Tracked (.eqReg (.arr Addr (freshExit (returnedName N [])) .one)
    (ghostProducer N []) (.new (temporary N [])) .emp) := by
  have e := (convert pick (mono (ghost_closed N) (fun _ h => h.1))).2
  exact .of_covered (covered_of_noReplace e)

theorem reverse :
    let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
    let X := LTyR.arr Addr (freshExit ((returnedName N []).substS σ.lift.lift)) Fx.one
    let u := (temporary N []).ren (Ren.wk (A := Addr)).lift
    (∃ ε : Fx, ε.nb ∧ Proven (.reg .tot X (.new u) .emp ε)) ∧
      ∀ m ε, ¬ Proven (.reg m X (.inhale Addr .emp u) .emp ε) := by
  intro σ X u
  have h := producer_exit σ (Test.code N).exactPre (certificate (N := N))
  rw [← wk_eq_subst] at h
  exact ⟨h, ghost_no_fresh N⟩

theorem ghost_call (a : Parameters.Call (Test.code N) Δ) {d e δ : Fx}
    (hk : Live.Tracked (.reg .part a.L.wk a.r
      (((freshExit (returnedName N [])).substS a.args.lift).star a.F.wk) δ)) :
    Proven (a.site d e).equation :=
  call_body a certificate compare hk

local macro "ok" : term => `(by unfold NoReplace; decide)

private theorem jump (v : Tm sig .pure Γ Addr) :
    E (N := N) (.reg .part (.arr Addr .emp .one) (.app .stoup v) .emp Fx.one) :=
  .app ok (.stoup ok) v (Fx.le_refl _)

theorem parallel :
    Proven ((Test.call N).site .none .none).equation := by
  apply ghost_call (δ := .none)
  apply Live.Tracked.of_covered
  apply covered_of_noReplace
  have t := jump (N := N) (Γ := [Addr, Addr]) (.var .z)
  have u := jump (N := N) (Γ := [Addr, Addr]) (.var (.s .z))
  let X := (freshExit (returnedName N [])).substS (Test.call N).args.lift
  have body : E (.reg .part (Test.call N).L.wk (Test.call N).r
      ((Assn.emp.star .emp).star (X.star .emp)) (Fx.none.both ((Fx.one.both .one).both .one))) := by
    refine .par (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok t u
      (fun _ => Machine.Acts.ret _ _) (fun _ => Machine.Acts.ret _ _) ?_
    exact .conseq ok (.app ok (.stoup ok) (.pair (.var (.s .z)) (.var .z)) (Fx.le_refl _))
      (fun _ _ _ => trivial)
  refine .subEffectReg ok (.conseq ok body ?_) (Fx.le_none _)
  exact fun _ w hw => ⟨emp, w, ⟨emp, emp, rfl, rfl, join_emp emp⟩, hw, join_comm (join_emp w)⟩

end SSA.BasePreservation.Generation.Proofs
