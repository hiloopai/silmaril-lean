module

public import Silmaril.Proofs.SSA.RecordDerivations.Products
import Silmaril.SSA.RuleCorrespondence.Control

/-! Normalize a projected jump under arbitrary typing rules, including invariance. -/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation Escape BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
    {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Γ)}

private def call : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg
  | .app t v => .app (norm t) v
  | r => r

private theorem call_wk (r : RTm (model N) Γ l .reg) : call (r.wk (A := A)) = (call r).wk := by
  cases r <;> try rfl
  case app v t => exact congrArg (fun a => RTm.app a v.wk) (norm_wk t)

private def EditCall : Site.J N → Prop
  | .reg _ L r P ε => Proven (.reg .part L (call r) P ε) ∧ Proven (.eqReg L r (call r) P)
  | _ => True

private theorem edit_call {i : Site.J N} (d : Proven i) : EditCall i := by
  have original : Proven i := d
  induction d
  all_goals try exact trivial
  all_goals try exact ⟨toMode_reg original (.part _), (toMode_reg original (.part _)).reflReg⟩
  case app d v h _ =>
    obtain ⟨a, b⟩ := (same_norm _).1 (toMode_lab d (.part _))
    exact ⟨.app a v h, .congApp b (fun _ => rfl)⟩
  case bot => exact ⟨.bot, .botEq _ _⟩
  case conseq d h ih => exact ⟨(ih d).1.conseq h, (ih d).2.conseqEq h⟩
  case narrowReg d h ih => exact ⟨(ih d).1.narrowReg h, (ih d).2.narrowEq h⟩
  case or d e ih ik => exact ⟨(ih d).1.or (ik e).1, (ih d).2.orEq (ik e).2⟩
  case exReg d ih =>
    have a := ih d
    simp only [EditCall, call_wk] at a
    exact ⟨a.1.exReg, a.2.exEq⟩
  case frameReg d F ih => exact ⟨(ih d).1.frameReg F, (ih d).2.frameEq F⟩
  case subEffectReg d h ih => exact ⟨(ih d).1.subEffectReg h, (ih d).2⟩
  case eqEffectReg d e a ih _ _ =>
    exact ⟨.eqEffectReg (ih d).1 ((ih d).2.symmReg.transReg e) a, (ih d).2⟩
  case thenReg d δ ih =>
    have a := (ih d).1.thenReg δ
    exact ⟨a, ChangeExits.region original a (ih d).2⟩
  case roInv d h G F δ ih => exact ChangeExits.invariant d (ih d).1 (ih d).2 h δ
  case forgetReg d ih => exact ih d

/-- Use the actual body of a lambda. Only opaque handlers require a jump. -/
noncomputable def run : RTm (model N) Γ l (.lab (.arr A)) → RTm (model N) (A :: Γ) l .reg
  | .lam r => r
  | t => .app t.wk (.var .z)

theorem run_wk (t : RTm (model N) Γ l (.lab (.arr A))) (Y : sig.Ty) :
    run (t.wk (A := Y)) = (run t).ren Ren.wk.lift := by
  have g : t.wk.wk (A := A) = (t.wk (A := A)).ren (Ren.wk (A := Y)).lift := by
    rw [← subst_ofRen, wk_eq_subst, wk_eq_subst, wk_eq_subst, subst_subst, subst_subst]
    congr 1
  cases t <;> first | rfl | exact congrArg (fun v => RTm.app v (.var .z)) g

private theorem simplify_jump {t : RTm (model N) Γ l (.lab (.arr A))} {ε : Fx}
    (d : Proven (.reg .part L.wk (.app t.wk (.var .z)) P ε)) :
    Proven (.eqReg L.wk (.app t.wk (.var .z)) (run t) P) := by
  cases t <;> try exact d.reflReg
  case lam r =>
    have e := (RootBeta.ValueStep.arrow (r.ren Ren.wk.lift) (.var .z)).contract d
    have f : (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
      rw [RTm.subst₁, ← subst_ofRen, subst_subst]
      rw [show (Subst.ofRen Ren.wk.lift).comp ((Subst.id _).cons (.var .z)) = Subst.id _ by
        funext B x; cases x <;> simp [Subst.comp, Subst.ofRen, Ren.lift, Tm.subst, Subst.id, Subst.cons, Ren.wk],
        RuleCorrespondence.subst_identity]
    rw [f] at e
    exact e.2

theorem run_eta {t : RTm (model N) Γ l (.lab (.arr A))} {φ : Fx}
    (d : Proven (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    Proven (.eqReg L.wk (.app t.wk (.var .z)) (run (norm t)) P) := by
  have a := edit_call (Abstraction.body d)
  simp only [EditCall, call, norm_wk] at a
  exact a.2.transReg (simplify_jump a.1)

end SSA.RecordDerivations.Proofs
