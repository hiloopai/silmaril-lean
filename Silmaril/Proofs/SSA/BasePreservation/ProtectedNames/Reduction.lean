module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Producer

/-! Eliminate the original typing and all producer grades from the
unresolved implication. Exclude also every implementation reachable by
a typed edit which passes either support test. -/

public section
namespace SSA.BasePreservation.ProtectedNames.Proofs
open Ref Nom SSA.Std Escape Parameters BaseStructure Standard Footprints

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {p : Code N Γ} {v : RTm (model N) Γ (.arr p.A) .reg} {j : Site.J N}

theorem edited (σ : Subst Γ Δ) (e : ChangeExits.Edit p.c v) (h : Eligible v p.Q σ)
    (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Code.typing, subst, ctx, csubst] at d
  obtain ⟨a, b⟩ := (e.subst σ).apply d
  have t := typed σ (Owned.of_exact p.exactPre) h p.nb a
  exact ProducerTest.alternative σ (ε := Fx.nbOnly) trivial t b

theorem original (d : Proven (trial p)) :
    Proven (.reg .tot (.arr p.A (freshExit p.Q) .one) p.c p.P Fx.nbOnly) := by
  refine .conseq (.exReg (𝓔 := HeapTypicality.effects N) (ε := Fx.nbOnly) d) ?_
  intro γ w hw
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  refine ⟨a, hw, ?_⟩
  change Disjoint (supp a) (supp γ)
  rwa [supp_name, Finset.disjoint_singleton_left]

theorem trial_iff :
    Proven (trial p) ↔ Proven (wk Addr (.reg .tot (.arr p.A (freshExit p.Q) .one) p.c p.P Fx.nbOnly)) :=
  ⟨fun d => (AddressTest.fresh_reg (original d)).mpr d, fun d => .conseq d (fun _ _ h => h.1)⟩

theorem trial_edited (d : Proven (trial p)) (e : ChangeExits.Edit p.c v)
    (h : Eligible v p.Q (Subst.ofRen (Ren.wk (A := Addr)))) : Proven (ProducerTest.fresh p) := by
  let u : Code N Γ := { p with ε := .nbOnly, nb := trivial }
  apply (ProducerTest.fresh_iff (p := u) (original d)).mp
  rw [← wk_subst]
  apply edited (p := u) _ e h
  exact (wk_subst u.typing Addr).symm ▸ trial_iff.mp d

theorem failure (d : Proven j) (bad : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (p : Code N Γ), ProducerTest.Escaping p ∧ Proven (trial p) ∧ Proven (ProducerTest.equation p) ∧
      (∀ v, ChangeExits.Edit p.c v → ¬ Eligible v p.Q (Subst.ofRen (Ren.wk (A := Addr)))) ∧
      ¬ Proven (ProducerTest.fresh p) := by
  obtain ⟨Γ, p, esc, _, ht, he, no⟩ := ProducerTest.failure d bad
  have t : Proven (trial p) :=
    trial_iff.mpr (.subEffectReg ht ⟨False.elim, False.elim, fun _ => p.nb⟩)
  exact ⟨Γ, p, esc, t, he, fun _ e h => no (trial_edited t e h), no⟩

theorem residual_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), ProducerTest.Escaping p →
        (∀ v, ChangeExits.Edit p.c v → ¬ Eligible v p.Q (Subst.ofRen (Ren.wk (A := Addr)))) →
        Proven (trial p) → Proven (ProducerTest.fresh p) := by
  constructor
  · intro all Γ p _ _ d
    let u : Code N Γ := { p with ε := .nbOnly, nb := trivial }
    have e := ProducerTest.before (p := u) (original d)
    exact (ProducerTest.fresh_iff (p := u) (original d)).mp (all _ Addr e)
  · intro test j A d
    by_contra bad
    obtain ⟨Γ, p, esc, t, _, h, no⟩ := failure d bad
    exact no (test Γ p esc h t)

end SSA.BasePreservation.ProtectedNames.Proofs
