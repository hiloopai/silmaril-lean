module

public import Silmaril.SSA.BasePreservation.Generation.Defs

/-! Replace a head location inhale by a name generator. New proof for
Neel Krishnaswami's base judgments. -/

public section

namespace SSA.BasePreservation.Generation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}

variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

private def Head : Site.J N → Prop
  | .reg μ L r P ε => ∀ u, r = .inhale Addr .emp u → Proven (.reg μ L (.new u) P ε)
  | _ => True

private theorem fresh {r : RTm (model N) (Addr :: Γ) l .reg}
    (d : Proven (.reg μ L.wk r (Assn.emp.star P.wk) ε)) :
    Proven (.reg μ L (.new r) P (Fx.none.both ε)) := by
  refine .subEffectReg (.new (𝓔 := HeapTypicality.effects N) (ε := ε) (.conseq d ?_)) ?_
  · exact fun _ w h => ⟨emp, w, rfl, h.1, join_comm (join_emp w)⟩
  · exact ⟨fun h => h.1.elim, fun h => h.1.elim, fun h => h.1.elim⟩

private theorem heads {j : Site.J N} (d : Proven j) : Head j := by
  induction d with
  | inhale d _ | inhaleTotal _ d _ => intro u h; cases h; exact fresh d
  | eqEffectReg d e t ih _ _ =>
    rintro u rfl
    have n := ih u rfl
    have g := Der.newInhale u (fun x => ⟨x, rfl⟩)
      (toMode_reg n (Mode.Below.part _)) (toMode_reg d (Mode.Below.part _))
    exact .eqEffectReg n (.transReg g e) t
  | conseq _ hp ih => exact fun u h => .conseq (ih u h) hp
  | narrowReg _ hl ih => exact fun u h => .narrowReg (ih u h) hl
  | or _ _ ih ik => exact fun u h => .or (ih u h) (ik u h)
  | exReg _ ih => rintro u rfl; exact .exReg (ih (u.ren Ren.wk.lift) rfl)
  | bot => exact fun _ _ => .bot
  | frameReg _ F ih => exact fun u h => .frameReg (ih u h) F
  | subEffectReg _ he ih => exact fun u h => .subEffectReg (ih u h) he
  | thenReg _ δ ih => exact fun u h => .thenReg (ih u h) δ
  | roInv _ hr G F δ ih => exact fun u h => .roInv (ih u h) hr G F δ
  | forgetReg _ ih => exact fun u h => .forgetReg (ih u h)
  | _ => first | exact trivial | intro u h; cases h

theorem head {r : RTm (model N) (Addr :: Γ) l .reg}
    (d : Proven (.reg μ L (.inhale Addr .emp r) P ε)) :
    Proven (.reg μ L (.new r) P ε) ∧ Proven (.eqReg L (.inhale Addr .emp r) (.new r) P) := by
  have h := heads d r rfl
  exact ⟨h, .symmReg (.newInhale r (fun x => ⟨x, rfl⟩)
    (toMode_reg h (Mode.Below.part _)) (toMode_reg d (Mode.Below.part _)))⟩

end SSA.BasePreservation.Generation.Proofs
