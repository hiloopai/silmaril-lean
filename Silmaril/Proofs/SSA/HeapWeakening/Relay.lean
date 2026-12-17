module

public import Silmaril.SSA.HeapWeakening.Defs
import Silmaril.SSA.RuleCorrespondence.Heap

/-! Transport the producer and both actual caller proofs. Through a
fresh allocation use the two typed expansions at the same reply. -/

public section
namespace SSA.HeapWeakening.Proofs
open Ref Nom SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence ObservationRelay SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {p : Parameters.Code N Γ} {R : Assn (model N) Δ} {ε : Fx}

theorem congruence : FreshCongruence (RuleCorrespondence.baseSpecs N) := by
  rintro Γ l L f v e F r t rfl h
  have eq := heap_fresh (v := v) h
  change WithHeap (.eqReg _ _ _ ((((specs N).sp .alloc).preAt v .unit).star _))
  rwa [alloc_preAt, emp_star]

-- Mask the exit on disabled inputs before recovering the grade. As in
-- IsolatedCell.recover, the mask is a pure assertion carried by emp.
private theorem recover (σ : Subst Γ Δ) {r : RTm (model N) Δ (.arr p.A) .reg}
    (visible : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden p.Q ((model N).substEnv σ δ))
    (d : WithHeap (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) r R Fx.none))
    (e : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) r R ε)) :
    WithHeap (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) r R ε) := by
  let K := LTyR.arr p.A ((freshExit (p.Q.substS σ.lift.lift)).and (CallDomain.enabled R).wk) Fx.one
  have a : WithHeap (.reg .tot K r R Fx.none) := by
    have b := d.frameReg (Assn.emp.and (CallDomain.enabled R))
    refine .conseq (.narrowReg b (.arr ?_ (Fx.le_refl _))) ?_
    · rintro ⟨δ, x⟩ w ⟨v, _, hv, ⟨rfl, hr⟩, hj⟩
      rw [join_func hj (join_emp v)]
      exact ⟨hv, hr⟩
    · exact fun _ w hw => ⟨w, emp, hw, ⟨rfl, ⟨w, hw⟩⟩, join_emp w⟩
  have sep : ExitGuard.Restricts K (.arr p.A ((freshExit p.Q).substS σ.lift) .one) := by
    refine ⟨rfl, fun _ _ k => target_subset σ _ k.1, ?_⟩
    rintro ⟨δ, x⟩ u v f g w ⟨k, hr⟩ z i j
    have test := (IsolatedCell.detects_iff σ δ p.uniquePost).mpr (.inr (visible δ hr))
    exact ⟨test x u v f g w k z i j, hr⟩
  exact .narrowReg (ExitGuard.region_of sep a e) (.arr (fun _ _ k => k.1) (Fx.le_refl _))

theorem strong (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ))
    (h : ProtectedNames.Relayed true (relay true p.c) ∨
      ProtectedNames.Relayed false (relay true p.c) ∧ ε.nb ∧
        ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden p.Q ((model N).substEnv σ δ))
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one)
      (relay true (p.c.subst σ)) R Fx.nbOnly) := by
  have t := (region_all congruence d).1
  rw [relay_subst] at t ⊢
  have hp : ∀ δ w, w ∈ R.sat δ → supp (𝔸 := N) w ⊆ supp ((model N).substEnv σ δ) :=
    fun δ w hw => Footprints.Owned.of_exact p.exactPre _ w (sub δ hw)
  have tighten {nb} (a : ProtectedNames.Relayed nb (relay true p.c)) :=
    ProtectedNames.tighten (ax := (RuleCorrespondence.baseSpecs N).ax) σ RuleCorrespondence.base_sound hp a t
  rcases h with h | ⟨h, hn, visible⟩
  · exact tighten h
  · exact .subEffectReg (recover σ visible (tighten h) t) ⟨False.elim, False.elim, fun _ => hn⟩

theorem ready (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ))
    (h : Ready p (relay true p.c)) (hn : ε.nb)
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one)
      (relay true (p.c.subst σ)) R Fx.nbOnly) := by
  refine strong σ sub ?_ d
  rcases h with a | ⟨a, v⟩
  · exact .inl a
  · exact .inr ⟨a, hn, fun δ ⟨w, hw⟩ => v _ ⟨w, sub δ hw⟩⟩

private theorem relay_ren {l : sig.LTy} (r : RTm (model N) Γ l .reg) (ρ : Ren Γ Δ) :
    relay true (r.ren ρ) = (relay true r).ren ρ := by
  rw [← subst_ofRen, relay_subst, subst_ofRen]

theorem site (s : Site N) (σ : Subst s.Γ Δ)
    (h : Ready (ProducerTest.code s) (relay true s.c) ∨ ¬ Collision s.Q σ)
    (c : WithHeap (subst (heapSubst N) s.produce σ))
    (a : WithHeap (subst (heapSubst N) s.left σ))
    (b : WithHeap (subst (heapSubst N) s.right σ)) : WithHeap (subst (heapSubst N) s.equation σ) := by
  simp only [Site.produce, Site.left, Site.right, Site.equation, subst, ctx, statement, RTm.subst, csubst,
    subst_skip, subst_ren_wk_lift] at c a b ⊢
  rcases h with h | h
  · have t := ready (p := ProducerTest.code s) σ (fun _ _ k => k) h s.nb c
    obtain ⟨left, x⟩ := region_all congruence a
    obtain ⟨right, y⟩ := region_all congruence b
    simp only [relay, relay_ren] at left right x y
    refine .transReg x (.transReg ?_ y.symmReg)
    exact .replace (relay true (s.r.subst σ.lift)) t trivial (fun _ => s.exactPre _)
      (subst_noChoice s.uniquePost σ) (fun z => ⟨z, rfl⟩) left right
  · rw [(commute_iff s.uniquePost σ).mpr h] at c
    exact .replace (s.r.subst σ.lift) c s.nb (fun _ => s.exactPre _)
      (subst_noChoice s.uniquePost σ) (fun z => ⟨z, rfl⟩) a b

end SSA.HeapWeakening.Proofs
