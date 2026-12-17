module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Conflict

/-! Invert a standalone acquisition. Invariance would need the read-only
flag at that very head, which the blocking frame rules out. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std SepAlg BaseStructure BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r : RTm (model N) Γ l .reg} {ε : Fx}

theorem dropFlags (h : WithHeap (.reg m L r P ε)) : WithHeap (.reg m L r P Fx.none) :=
  .subEffectReg h (Fx.le_none _)

theorem hideUnit (h : WithHeap (.reg m L.wk (r.wk (A := .unit)) P.wk ε)) :
    WithHeap (.reg m L r P ε) :=
  .conseq (.exReg (𝓔 := HeapTypicality.effects N) (ε := ε) h) (fun _ _ hw => ⟨(), hw⟩)

theorem withheld {A : sig.Ty} (h : Blockable (Q.wk (A := .unit))) :
    Blockable ((Q.wk (A := A)).wk (A := .unit)) :=
  fun δ w => h δ.1 w

private def Peel : Site.J N → Prop
  | .reg m L t P _ => ∀ (Q : Assn (model N) _) (r : RTm (model N) _ _ .reg),
      t = .inhale .unit Q.wk r.wk → Blockable (Q.wk (A := .unit)) →
      WithHeap (.reg m L r (Q.star P) Fx.none)
  | _ => True

private theorem play {j : Site.J N} (h : WithHeap j) : Peel j := by
  induction h with
  | inhale d _ | inhaleTotal _ d _ =>
    intro Q r eq _
    cases eq
    exact hideUnit (dropFlags d)
  | eqEffectReg _ _ _ a _ _ | subEffectReg _ _ a => exact a
  | thenReg _ δ a => exact fun Q r e b => dropFlags (.thenReg (a Q r e b) δ)
  | roInv d hr G F δ _ =>
    rintro Q r rfl b
    apply dropFlags (.conseq .bot ?_)
    rintro γ _ ⟨_, _, _, ⟨p, _, ⟨hp, _⟩, _⟩, _⟩
    exact ((flags b d ⟨p, hp⟩).2.1 hr).elim
  | narrowReg _ he a => exact fun Q r e b => .narrowReg (a Q r e b) he
  | conseq _ he a =>
    intro Q r e b
    refine .conseq (a Q r e b) ?_
    exact fun γ _ ⟨x, y, hx, hy, z⟩ => ⟨x, y, hx, he γ hy, z⟩
  | frameReg _ F a =>
    intro Q r e b
    rw [← Std.star_assoc]
    exact .frameReg (a Q r e b) F
  | exReg _ a =>
    rintro Q r rfl b
    have t := a Q.wk r.wk (by
      rw [wk_eq_subst, RTm.subst, Assn.substS_wk, subst_wk, ← wk_eq_subst,
        Assn.substS_ofRen, ← Assn.wk_eq_ren]) (withheld b)
    refine .conseq (.exReg (𝓔 := HeapTypicality.effects N) (ε := Fx.none) t) ?_
    exact fun _ _ ⟨p, f, hp, ⟨x, hf⟩, k⟩ => ⟨x, p, f, hp, hf, k⟩
  | or _ _ a c =>
    intro Q r e b
    refine .conseq (.or (a Q r e b) (c Q r e b)) ?_
    exact fun _ _ ⟨x, y, hx, hy, z⟩ => hy.imp (fun v => ⟨x, y, hx, v, z⟩) (fun v => ⟨x, y, hx, v, z⟩)
  | bot => exact fun _ _ _ _ => dropFlags (.conseq .bot (fun _ _ ⟨_, _, _, h, _⟩ => h.elim))
  | forgetReg _ a => exact fun Q r e b => .forgetReg (a Q r e b)
  | _ => first | exact trivial | intro _ _ eq; cases eq

theorem peel (b : Blockable (Q.wk (A := .unit)))
    (h : WithHeap (.reg m L (.inhale .unit Q.wk r.wk) P ε)) :
    WithHeap (.reg m L r (Q.star P) Fx.none) :=
  play h Q r rfl b

end SSA.HeapGhostLowering.Proofs
