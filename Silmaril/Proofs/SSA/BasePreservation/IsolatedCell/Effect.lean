module

public import Silmaril.Proofs.SSA.BasePreservation.IsolatedCell.Detect

/-! Restrict the exit test to the enabled inputs by using an empty frame. -/

public section
namespace SSA.BasePreservation.IsolatedCell.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {R : Assn (model N) Δ} {U : Assn (model N) (A :: Δ)} {Q : Assn (model N) (A :: Addr :: Γ)}
  {r : RTm (model N) Δ (.arr A) .reg} {ε φ η : Fx} {m n : Mode}

private theorem mask (d : Proven (.reg m (.arr A U φ) r R η)) :
    Proven (.reg m (.arr A (U.and (CallDomain.enabled R).wk) φ) r R η) := by
  have e := Der.frameReg d (Assn.emp.and (CallDomain.enabled R))
  refine .conseq (.narrowReg e (.arr ?_ (Fx.le_refl _))) ?_
  · rintro ⟨δ, a⟩ w ⟨x, _, hx, ⟨rfl, hr⟩, h⟩
    rw [join_func h (join_emp x)]
    exact ⟨hx, hr⟩
  · exact fun _ w k => ⟨w, emp, k, ⟨rfl, ⟨w, k⟩⟩, join_emp w⟩

variable (σ : Subst Γ Δ)

theorem separates_iff (q : NoChoice Q) :
    ExitGuard.Separates (freshExit (Q.substS σ.lift.lift)) ((freshExit Q).substS σ.lift) ↔
      ∀ δ, supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∨ ¬ Hidden Q ((model N).substEnv σ δ) := by
  constructor
  · intro h δ
    exact (detects_iff σ δ q).mp (fun a => h (δ, a))
  · rintro h ⟨δ, a⟩
    exact (detects_iff σ δ q).mpr (h δ) a

theorem recover (ok : ∀ δ, (R.sat δ).Nonempty → Detects Q σ δ)
    (d : Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) φ) r R η))
    (e : Proven (.reg n (.arr A ((freshExit Q).substS σ.lift) φ) r R ε)) :
    Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) φ) r R ε) := by
  have h := mask d
  let K := LTyR.arr A ((freshExit (Q.substS σ.lift.lift)).and (CallDomain.enabled R).wk) φ
  let L := LTyR.arr A ((freshExit Q).substS σ.lift) φ
  refine .narrowReg (ExitGuard.region (K := K) (L := L) ⟨rfl, ?_, ?_⟩ h e) (.arr (fun _ _ k => k.1) (Fx.le_refl _))
  · exact fun _ _ k => target_subset σ _ k.1
  · rintro ⟨δ, a⟩ x y f g w ⟨k, hr⟩ u i j
    exact ⟨ok δ hr a x y f g w k u i j, hr⟩

open Parameters ProtectedNames
variable {p : Code N Γ} {c : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ}

theorem typed (hp : Footprints.Owned P) (q : NoChoice Q) (h : Check false c)
    (ok : ∀ γ, (P.sat γ).Nonempty → ¬ Hidden Q γ)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) ε) :=
  recover σ (fun δ k => (detects_iff σ δ q).mpr (.inr (ok _ k))) (total_exit σ hp h d) d

theorem edited {v : RTm (model N) Γ (.arr p.A) .reg}
    (e : ChangeExits.Edit p.c v) (h : Check false v) (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ)
    (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Code.typing, subst, ctx, csubst] at d
  obtain ⟨a, b⟩ := (e.subst σ).apply d
  exact ProducerTest.alternative σ p.nb (typed σ (Footprints.Owned.of_exact p.exactPre) p.uniquePost h ok a) b

end SSA.BasePreservation.IsolatedCell.Proofs
