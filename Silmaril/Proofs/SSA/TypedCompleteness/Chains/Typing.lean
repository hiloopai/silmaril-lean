module

public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Guard

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Chains.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {l : sig.LTy} {r : RTm (model N) Γ l .reg}

private theorem shape (hc : Chain r) : ∃ A, l = .arr A := by
  induction hc with
  | ret _ => exact ⟨_, rfl⟩
  | alloc _ _ ih => exact ih

theorem typed_op {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {ε : Fx} {m : Mode}
    {v : Tm sig .pure Γ (.base .val)} {t : RTm (model N) (.base .loc :: Γ) l .reg}
    (h : Der (specs N) (effects N) (.reg m L.wk t (added v P) ε)) (he : Fx.detNb.le ε) :
    Der (specs N) (effects N) (.reg m L (.op .alloc v t) P ε) := by
  refine .subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both ε) ?_ (Fx.le_both he (Fx.le_refl ε))
  exact .conseq (.opFresh (𝓔 := effects N) (f := SEOp.alloc) (F := P) (ε := ε) v .unit rfl h)
    (fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩)

private theorem total_ren (hc : Chain r) (ρ : Ren Γ Δ) {ε φ : Fx} (he : Fx.detNb.le ε) (he' : φ.le ε)
    {L : LTyR (model N) Δ l} {P : Assn (model N) Δ} (h : Uniform L (r.ren ρ) P) :
    Der (specs N) (effects N) (.reg .tot (L.set φ) (r.ren ρ) P ε) := by
  induction hc generalizing Δ with
  | ret v =>
    cases L
    obtain ⟨k, hk⟩ := h
    exact .conseq (.app .stoup _ he') (fun γ w hw => hk γ w hw)
  | @alloc Γ l v s hs ih =>
    obtain ⟨A, rfl⟩ := shape hs
    cases L with
    | arr _ U ψ =>
      let L := LTyR.arr A U ψ
      let t := s.ren ρ.lift
      have ht := chain_ren hs ρ.lift
      obtain ⟨k, hk⟩ := h
      obtain ⟨B, hb⟩ := covered (candidate (v.ren ρ) ht k L) hk
      refine .conseq (.exReg (A := B) ?_) hb
      refine typed_op ?_ he
      have hh : Uniform (L.wk.wk (A := .base SBase.loc)) (t.ren (Ren.wk (A := B)).lift)
          (added (v.ren ρ).wk (guardNames B (candidate (v.ren ρ) ht k L))) :=
        ⟨k, fun _ _ hw => guard_pass ht hw⟩
      unfold t at hh
      rw [ren_comp] at hh
      have d := ih _ hh
      rw [← ren_comp] at d
      exact d

theorem total {r : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ}
    {U : Assn (model N) (A :: Γ)} {φ ψ ε : Fx} (hc : Chain r)
    (h : Uniform (.arr A U ψ) r P) (he : Fx.detNb.le ε) (hx : φ.le ε) :
    Der (specs N) (effects N) (.reg .tot (.arr A U φ) r P ε) := by
  have e := chain_id hc
  have d := total_ren hc (Ren.id Γ) he hx (e.symm ▸ h)
  rwa [e] at d

end SSA.TypedCompleteness.Chains.Proofs
