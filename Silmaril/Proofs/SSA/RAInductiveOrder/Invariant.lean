module

public import Silmaril.SSA.RAInductiveOrder.Defs

/-!
# Native safety on semantic premises

The partial argument uses Neel Krishnaswami's SC segment end lemma and
his proof of invariant safety. For total steps we reuse the SC repair.
-/

public section

namespace SSA.RAInductiveOrder.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg RunEffects.Judgment
open scoped ProdAlg

variable {A Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A Mem]
  (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop}
  {j : CJudg (thr A) (eff A)}

-- Only the safety component of invariant strengthening needs a segment test.
-- At a partial exit the lockset may have changed.
private theorem partial_inv {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {r : CTm (thr A) Γ ξ l .reg} {P I F : CAssn (thr A) Γ}
    (free : I.LocksetFree) (ends : Restores r ((P.and I).star F))
    (h : CValidReg L r P) (φ : Fx) :
    CValidReg (((L.and I).star F).seq φ) r ((P.and I).star F) := by
  intro γ q hq D env known
  have endAt := ends γ q hq
  obtain ⟨p, f, ⟨pre, inv⟩, frame, join⟩ := hq
  have hs : SafeAt L γ D (r.den γ) p :=
    h γ p pre D env ((supp_left_of_join Heap.w1 join).trans known)
  have kept : SafeAt (L.and I) γ D (r.den γ) p := by
    refine Machine.SafeDRev.conseq (Machine.SafeDRev.of_ends hs (endAt p f join D env known))
      (fun _ y hy => ?_) (fun _ => subset_rfl)
    obtain ⟨⟨O, post⟩, world, handles⟩ := hy
    have part : y.2 = p.1 := Prod.ext world handles
    refine ⟨O, ?_⟩
    rw [LTyR.at_and]
    refine ⟨post, ?_⟩
    rw [part]
    exact free γ p O inv
  exact ((kept.frame frame join).narrow fun _ => by rw [LTyR.at_seq] :
    SafeAt (((L.and I).star F).seq φ) γ D (r.den γ) q)

-- Discharge the SC safety and effect obligations first. In total mode the
-- SC conclusion already entails native safety. In partial mode use a
-- separate threadwise argument.
theorem step_single {c : SSA.Ref.CRuleD16} {Ax : CAx (thr A)}
    (st : RunOrder.Ref.CStep (specs A).lift (eff A) Ax
      (fun i => i.SemInOrder (Specified.Ref.raSafety R specs_valid) (fun _ => poolEqRuns A)) c j)
    (ty : j.IsTy) (test : c = .roInv → RestoresInput j) :
    j.SemInOrder (Specified.Ref.raSafety R specs_valid) (fun _ => poolEqRuns A) := by
  have guard : c = .roInv → Guard .roInv j := by
    intro h
    subst c
    cases st with
    | roInv => exact fun _ => test rfl
  have sc := standard_typing_step st ty guard (fun _ h => ((RAStandardOrder.native_iff R specs_valid).1 h).1)
  have safe : Lockset.Ref.CJudg.TySafeIn (Specified.Ref.raSafety R specs_valid) j := by
    by_cases ro : c = .roInv
    · subst c
      cases st with
      | roInv μ hv _ I F lf δ =>
        cases μ with
        | part =>
          exact (raPart_validReg_sc R).2
            (partial_inv (lf rfl) (test rfl) ((raPart_validReg_sc R).1 hv.1) _)
        | tot => exact (raTot_validReg_sc R).2 sc.1
    by_cases reg : c = .eqEffectReg
    · subst c
      cases st with
      | eqEffectReg _ hv _ _ => exact hv.1
    by_cases lab : c = .eqEffectLab
    · subst c
      cases st with
      | eqEffectLab _ hv hN _ _ =>
        exact SafeRel.ValidLab.sub hv.1 fun γ e => (LTyR.at_eq_of_set_eq hN γ e).superset
    exact RunOrder.Ref.CStep.safeIn _ ro reg lab (fun _ h => h.tySafe) st
  cases j with
  | reg | lab => exact ⟨safe, sc.2⟩
  | eqReg | eqLab => exact ty.elim

open RunEffects.TotalInvariant

theorem bad_single {U : Type} [NomSepAlg ℕ U] (O : RAV.Over (model ℕ).Mt U) (μ : Mode) :
    let N := fun (a : CJudg T (eff ℕ)) => a.SemInOrder (Specified.Ref.raSafety O specs_valid)
      (fun _ => poolEqRuns ℕ)
    let a := CJudg.reg (𝓔 := eff ℕ) μ target parallel start (Fx.one.both Fx.one)
    RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ) N .roInv a ∧ ¬ N a := by
  intro N a
  have premise : N (.reg μ post parallel pre Fx.one) := by
    cases μ with
    | part => exact ⟨(raPart_validReg_sc O).2 (CValidRegT.forget receiver.1), counterexample.2.1⟩
    | tot => exact ⟨(raTot_validReg_sc O).2 receiver.1, counterexample.2.1⟩
  refine ⟨.roInv μ premise trivial inv .emp (fun _ => independent) Fx.one, ?_⟩
  intro result
  cases μ with
  | part => exact not_threadwise ((raPart_validReg_sc O).1 result.1)
  | tot => exact not_total ((raTot_validReg_sc O).1 result.1)

end SSA.RAInductiveOrder.Proofs
