module

public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Comparison
public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Fixed

/-! Ordinary typings suffice. Get the partial donor from the original
comparison, check the receiver and donor separately, then borrow
nonblocking. No transfer in either input proof needs replay. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Ref SSA.Std BaseStructure Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {G : Assn (model N) Δ} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {r s : RTm (model N) Γ l .reg} {ε : Fx} {p : Parameters.Code N Γ}

theorem fixed_pair (g : Reservation G) (c : Fixed false r) (v : Fixed true s)
    (d : Proven (.reg .tot L r P ε)) (e : Proven (.eqReg L r s P)) :
    Checked G (.reg .tot (L.set .one) r P Fx.nbOnly) := by
  have a := receiver g c d
  have b := provider g v (Endpoints.region (fun _ _ _ _ k => k) e).2
  have k : Checked G (.eqReg (L.set .one) r s P) := .eqReg (.effEq e (LTyR.set_set _ _ _).symm)
  have t := Step.eqEffectReg (Sg := specs N) (𝓔 := HeapTypicality.effects N) a k b
  exact .infer (uniform g t trivial) t (fun _ x => x)

theorem fixed_trial {u : RTm (model N) (Addr :: Γ) (.arr p.A) .reg} (key : AllocationKeys.Allocated p.P p.Q)
    (c : Fixed false p.c) (v : Fixed true u)
    (d : Proven (.reg .tot ((LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)) p.c.wk (p.P.wk.and .fresh) ε))
    (e : Proven (.eqReg ((LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)) p.c.wk u (p.P.wk.and .fresh))) :
    Proven (ProducerTest.fresh p) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  have k : Fixed false (p.c.wk (A := Addr)) := by rw [wk_eq_subst]; exact substitute c σ
  exact trial key (fixed_pair (reservation σ) k v d e)

theorem fixed_equation (σ : Subst Γ Δ) {u : RTm (model N) Δ (.arr p.A) .reg} (key : AllocationKeys.Allocated p.P p.Q)
    (c : Fixed false p.c ∨ ProtectedNames.Check false p.c) (v : Fixed true u)
    (d : Proven (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) ε))
    (e : Proven (.eqReg (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) u (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  have g := reservation (N := N) σ
  have h := Footprints.Owned.of_exact p.exactPre
  have t : Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) (p.c.subst σ) (p.P.substS σ) Fx.none) := by
    cases c with
    | inl c => exact retype σ h key (fun _ _ x => x) (receiver g (substitute c σ) d)
    | inr c => exact ProtectedNames.total_exit σ h c d
  exact donor σ key (ε := Fx.nbOnly) trivial t e (provider g v (Endpoints.region (fun _ _ _ _ k => k) e).2)

end SSA.BasePreservation.GhostKeyTransfer.Proofs
