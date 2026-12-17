module

public import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Replay

/-! At the stronger exit type only the transformed implementation.
At unrestricted exits use the equation to recover the original terms. -/

public section
namespace SSA.BasePreservation.ObservationRelay.Proofs
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {p : Code N Γ} {v : RTm (model N) Γ (.arr p.A) .reg}
  {b : Bool} {R : Rule → Prop} (σ : Subst Γ Δ)

private theorem restore (h : Ready p v)
    (d : Proven (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (v.subst σ) (p.P.substS σ) p.ε)) :
    Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) (v.subst σ) (p.P.substS σ) Fx.nbOnly) := by
  have hp := Footprints.Owned.of_exact p.exactPre
  rcases h with h | ⟨h, visible⟩
  · exact ProtectedNames.nonblocking_relayed σ hp h d
  have e := ProtectedNames.total_relayed σ hp h d
  have c := IsolatedCell.recover σ (fun δ k => (IsolatedCell.detects_iff σ δ p.uniquePost).mpr (.inr (visible _ k))) e d
  exact .subEffectReg c ⟨False.elim, False.elim, fun _ => p.nb⟩

theorem edited (e : ChangeExits.Edit p.c v) (h : Ready p (relay false v))
    (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Code.typing, subst, ctx, csubst] at d
  obtain ⟨t, x⟩ := (e.subst σ).apply d
  obtain ⟨u, y⟩ := region (b := false) (fun _ => rfl) (toOn t)
  rw [reindex] at u y
  exact ProducerTest.alternative σ (ε := Fx.nbOnly) trivial (restore σ h u) (x.transReg y)

theorem equation (ok : R .opFresh → b = false) (h : Ready p (relay b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Code.typing, subst, ctx, csubst] at d
  obtain ⟨t, e⟩ := region ok d
  rw [reindex] at t e
  exact ProducerTest.alternative σ (ε := Fx.nbOnly) trivial (restore σ h t) e

theorem fresh (ok : R .opFresh → b = false) (h : Ready p (relay b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) := by
  let q := { p with c := relay b p.c, ε := Fx.nbOnly, nb := trivial }
  obtain ⟨a, e⟩ := region ok d
  rw [weaken] at a e
  have t : Proven (wk Addr q.typing) := ProtectedNames.trial_iff.mp (show Proven (ProtectedNames.trial q) from a)
  rw [← wk_subst] at t
  let τ := Subst.ofRen (Ren.wk (A := Addr) (Γ := Γ))
  simp only [Code.typing, subst, ctx, csubst] at t
  have u := restore (p := q) (v := q.c) τ h t
  have z := ProducerTest.alternative (p := q) τ (ε := Fx.nbOnly) trivial u (.reflReg (.forgetReg u))
  have k := (wk_subst (ProducerTest.equation q) Addr) ▸ z
  exact .transReg (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.le_refl _)))
    (.conseqEq k (fun _ _ x => x.1))

theorem trial_edited (e : ChangeExits.Edit p.c v) (h : Ready p (relay false v))
    (d : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) := by
  let u : Code N Γ := { p with ε := .nbOnly, nb := trivial }
  apply (ProducerTest.fresh_iff (p := u) (ProtectedNames.original d)).mp
  rw [← wk_subst]
  apply edited (p := u) _ e h
  exact (wk_subst u.typing Addr).symm ▸ ProtectedNames.trial_iff.mp d

theorem passes (s : Site N) (h : Passes s) (τ : Subst s.Γ Δ)
    (d : Proven (subst (heapSubst N) s.produce τ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation (ProducerTest.code s)) τ) := by
  rcases h with ⟨v, e, h⟩ | ⟨h, a⟩
  · exact edited (p := ProducerTest.code s) τ e h d
  apply equation (R := Ordinary) τ (fun g => (g.2 rfl).elim) h
  exact on_subst (heapSubst N) (by unfold Ordinary; decide) (fun _ => by unfold Ordinary; decide)
    a τ (fun g => (g.1 rfl).elim)

end SSA.BasePreservation.ObservationRelay.Proofs
