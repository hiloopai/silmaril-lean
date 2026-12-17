module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.PointerFlow.Transport
public import Silmaril.SSA.BasePreservation.ObservationRelay.Thms

/-! Compare a producer at the ordinary exit. The proof of the new
equation can then be used at a nested replacement. -/

public section
namespace SSA.BasePreservation.PointerFlow.Proofs
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {p : Code N Γ}
  {v : RTm (model N) Γ (.arr p.A) .reg}

theorem staged (edit : ChangeExits.Edit p.c v) (h : Checked (ObservationRelay.relay false v))
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) := by
  have f := edit.subst (Subst.ofRen (Ren.wk (A := Addr)))
  simp only [← wk_eq_subst] at f
  obtain ⟨u, x⟩ := f.apply d
  have y := (ObservationRelay.region u).2
  rw [wk_eq_subst v, ObservationRelay.relay_subst, ← wk_eq_subst, ← wk_eq_subst] at y
  exact compare h ok d (x.transReg y)

theorem passes (s : Site N) (h : Passes s) (τ : Subst s.Γ Δ)
    (d : Proven (subst (heapSubst N) s.produce τ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation (ProducerTest.code s)) τ) := by
  have k := d
  simp only [Site.produce, subst, ctx, csubst] at k
  rcases h with ⟨ok, h | ⟨v, edit, h⟩⟩
  · exact equation (p := ProducerTest.code s) τ h ok d (.reflReg (.forgetReg k))
  obtain ⟨u, x⟩ := (edit.subst τ).apply k
  have y := (ObservationRelay.region u).2
  rw [ObservationRelay.relay_subst] at y
  exact equation (p := ProducerTest.code s) τ h ok d (x.transReg y)

end SSA.BasePreservation.PointerFlow.Proofs
